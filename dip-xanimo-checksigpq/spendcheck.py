#!/usr/bin/env python3
"""A second implementation of OP_CHECKSIGPQVERIFY spends, written from the text of
dip-xanimo-checksigpq: the opcode's steps, the digest, the output, the scriptSig
rule and the count of signature operations. It shares no code with the
reference branch, and it reads no more of a script than those sections need:
an opcode it does not implement stops it with no result.

ML-DSA is verified by dilithium-py and SLH-DSA by the slh-dsa package, both from
PyPI (pip install dilithium-py slh-dsa). Falcon-512 is verified here, from the
Falcon specification and the encoding rules the document adds.

Where the document says only that an input fails, the name given for the
refusal is the one the vector file uses.

usage: spendcheck.py spends.json        check a file of vectors
       import spendcheck                run_spend(tx hex, spent, falcon) -> name

This file is licensed under the 2-clause BSD license.
"""
import hashlib
import json
import struct
import sys

CTX = b"dogecoin-checksigpq-v1"

# byte -> (name, public key bytes, signature bytes), as the document's table
ALGS = {0x02: ("slh", 32, 7856), 0x03: ("ml44", 1312, 2420), 0x05: ("ml87", 2592, 4627)}
FALCON = {0x01: ("falcon", 897, 666)}
# the reserved bytes of the second table, which succeed unchecked where they are not accepted
RESERVED = (0x01, 0x04)

OP_CHECKSIGPQVERIFY = 0xb8


def sha256(b):
    return hashlib.sha256(b).digest()


def hash160(b):
    return hashlib.new("ripemd160", sha256(b)).digest()


class Fail(Exception):
    """The input is refused. args[0] is a name for why."""


class Unsupported(Exception):
    """An opcode this file does not implement. Nothing is concluded."""


# ---------------------------------------------------------------- transaction

class Reader:
    def __init__(self, b):
        self.b, self.p = b, 0

    def take(self, n):
        if self.p + n > len(self.b):
            raise ValueError("short read")
        v = self.b[self.p:self.p + n]
        self.p += n
        return v

    def compact(self):
        n = self.take(1)[0]
        if n < 0xfd:
            return n
        return int.from_bytes(self.take({0xfd: 2, 0xfe: 4, 0xff: 8}[n]), "little")


def parse_tx(raw):
    r = Reader(raw)
    version = struct.unpack("<i", r.take(4))[0]
    nin = r.compact()
    if nin == 0:
        raise ValueError("witness serialisation is not read here")
    vin = []
    for _ in range(nin):
        outpoint = r.take(36)
        script = r.take(r.compact())
        sequence = struct.unpack("<I", r.take(4))[0]
        vin.append((outpoint, script, sequence))
    vout = []
    for _ in range(r.compact()):
        value = struct.unpack("<q", r.take(8))[0]
        vout.append((value, r.take(r.compact())))
    locktime = struct.unpack("<I", r.take(4))[0]
    if r.p != len(raw):
        raise ValueError("bytes after the transaction")
    return version, vin, vout, locktime


def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b"\xfd" + struct.pack("<H", n)
    if n <= 0xffffffff:
        return b"\xfe" + struct.pack("<I", n)
    return b"\xff" + struct.pack("<Q", n)


def ser_script(s):
    return compact(len(s)) + s


def ser_out(value, script):
    return struct.pack("<q", value) + ser_script(script)


# --------------------------------------------------------------------- digest

def digest(tx, spent, index, hash_type, script_code):
    """The digest of the document's section of that name, or None where it is undefined."""
    version, vin, vout, locktime = tx
    anyone = hash_type & 0x80
    out_type = hash_type & 0x7f
    tag = sha256(b"DogecoinPQSighash")
    m = tag + tag + b"\x00" + bytes([hash_type])
    m += struct.pack("<i", version) + struct.pack("<I", locktime)
    if not anyone:
        m += sha256(b"".join(i[0] for i in vin))
        m += sha256(b"".join(struct.pack("<q", v) for v, _ in spent))
        m += sha256(b"".join(ser_script(s) for _, s in spent))
        m += sha256(b"".join(struct.pack("<I", i[2]) for i in vin))
    if out_type == 1:
        m += sha256(b"".join(ser_out(v, s) for v, s in vout))
    m += b"\x00"
    if anyone:
        m += vin[index][0] + ser_out(*spent[index]) + struct.pack("<I", vin[index][2])
    else:
        m += struct.pack("<I", index)
    if out_type == 3:
        if index >= len(vout):
            return None
        m += sha256(ser_out(*vout[index]))
    m += sha256(ser_script(script_code))
    return sha256(m)


# ------------------------------------------------------------------ verifiers

Q = 12289


def falcon512_verify(pk, msg, sig):
    """Falcon-512 with the padded 666-byte signature, and the document's encoding rules."""
    if len(pk) != 897 or pk[0] != 0x09:
        return False
    bits = int.from_bytes(pk[1:], "big")
    h = [(bits >> (14 * (511 - i))) & 0x3fff for i in range(512)]
    if any(x >= Q for x in h):
        return False
    if len(sig) != 666 or sig[0] != 0x39:
        return False
    salt, comp = sig[1:41], sig[41:]
    total = len(comp) * 8

    def bit(i):
        return (comp[i >> 3] >> (7 - (i & 7))) & 1

    s2 = []
    pos = 0
    for _ in range(512):
        if pos + 8 > total:
            return False
        sign = bit(pos)
        low = 0
        for j in range(1, 8):
            low = (low << 1) | bit(pos + j)
        pos += 8
        high = 0
        while True:
            if pos >= total:
                return False
            b = bit(pos)
            pos += 1
            if b:
                break
            high += 1
            if high > 15:           # above 2047
                return False
        v = (high << 7) | low
        if sign and v == 0:         # -0
            return False
        s2.append(-v if sign else v)
    if any(bit(i) for i in range(pos, total)):   # left-over bits and padding
        return False
    # hash to a point: 16-bit big-endian words of SHAKE256(salt || message) below 5q
    want = 4096
    c = []
    while len(c) < 512:
        stream = hashlib.shake_256(salt + msg).digest(want)
        c = []
        for i in range(0, want, 2):
            t = (stream[i] << 8) | stream[i + 1]
            if t < 61445:
                c.append(t % Q)
                if len(c) == 512:
                    break
        want *= 2
    # s1 = c - s2 h in Z_q[x]/(x^512 + 1)
    prod = [0] * 512
    for a in range(512):
        sa = s2[a]
        if sa == 0:
            continue
        for b in range(512):
            k = a + b
            if k < 512:
                prod[k] += sa * h[b]
            else:
                prod[k - 512] -= sa * h[b]
    norm = 0
    for i in range(512):
        x = (c[i] - prod[i]) % Q
        if x > Q >> 1:
            x -= Q
        norm += x * x + s2[i] * s2[i]
    return norm <= 34034726


def verify(name, pk, sig, msg):
    try:
        if name == "ml44":
            from dilithium_py.ml_dsa import ML_DSA_44
            return bool(ML_DSA_44.verify(pk, msg, sig, ctx=CTX))
        if name == "ml87":
            from dilithium_py.ml_dsa import ML_DSA_87
            return bool(ML_DSA_87.verify(pk, msg, sig, ctx=CTX))
        if name == "slh":
            from slhdsa import PublicKey, sha2_128s
            return bool(PublicKey.from_digest(pk, sha2_128s).verify_pure(msg, sig, CTX))
        if name == "falcon":
            return falcon512_verify(pk, b"\x00" + bytes([len(CTX)]) + CTX + msg, sig)
    except Unsupported:
        raise
    except Exception:
        return False
    raise Unsupported(name)


# --------------------------------------------------------------------- script

def parse_script(script):
    """(opcode, data or None) for each opcode. Raises Fail where a push runs off the end."""
    i, n, out = 0, len(script), []
    while i < n:
        op = script[i]
        i += 1
        if op <= 0x4e:
            if op < 0x4c:
                ln = op
            else:
                w = {0x4c: 1, 0x4d: 2, 0x4e: 4}[op]
                if i + w > n:
                    raise Fail("BAD_OPCODE")
                ln = int.from_bytes(script[i:i + w], "little")
                i += w
            if i + ln > n:
                raise Fail("BAD_OPCODE")
            out.append((op, script[i:i + ln]))
            i += ln
        else:
            out.append((op, None))
    return out


def opcodes_until_error(script):
    try:
        return parse_script(script)
    except Fail:
        # read as far as it parses, as a scan that stops at the first bad push does
        out, i, n = [], 0, len(script)
        while i < n:
            op = script[i]
            i += 1
            if op <= 0x4e:
                if op < 0x4c:
                    ln = op
                else:
                    w = {0x4c: 1, 0x4d: 2, 0x4e: 4}[op]
                    if i + w > n:
                        break
                    ln = int.from_bytes(script[i:i + w], "little")
                    i += w
                if i + ln > n:
                    break
                out.append((op, script[i:i + ln]))
                i += ln
            else:
                out.append((op, None))
        return out


def has_opcode(script, opcode):
    return any(op == opcode and data is None for op, data in opcodes_until_error(script))


def push_only(script):
    try:
        return all(op <= 0x60 for op, _ in parse_script(script))
    except Fail:
        return False


def shortest_pushes(script):
    """Every push is the shortest that carries its data."""
    for op, data in parse_script(script):
        if data is None:
            continue
        n = len(data)
        if n == 0:
            ok = op == 0x00
        elif n == 1 and (1 <= data[0] <= 16 or data[0] == 0x81):
            ok = False                      # OP_1 to OP_16 and OP_1NEGATE carry these
        elif n <= 75:
            ok = op == n
        elif n <= 255:
            ok = op == 0x4c
        elif n <= 65535:
            ok = op == 0x4d
        else:
            ok = True
        if not ok:
            return False
    return True


def truthy(v):
    for i, b in enumerate(v):
        if b:
            return not (i == len(v) - 1 and b == 0x80)
    return False


class Spend:
    def __init__(self, tx, spent, index, falcon):
        self.tx, self.spent, self.index = tx, spent, index
        self.algs = dict(ALGS)
        if falcon:
            self.algs.update(FALCON)


def run_checksigpq(stack, script, separator_run, spend):
    # the numbered steps of "The opcode"
    if not stack:
        raise Fail("INVALID_STACK_OPERATION")
    commitment = stack[-1]
    if len(commitment) != 33:
        raise Fail("PQ_COMMITMENT")
    if commitment[0] not in spend.algs:
        if commitment[0] >= 0x80 or commitment[0] in RESERVED:
            return
        raise Fail("PQ_COMMITMENT")
    if separator_run:
        raise Fail("PQ_CODESEPARATOR")
    name, P, S = spend.algs[commitment[0]]
    p = -(-P // 520)
    s = -(-(S + 1) // 520)
    if len(stack) < 1 + p + s:
        raise Fail("INVALID_STACK_OPERATION")
    key_items = stack[len(stack) - 1 - p:len(stack) - 1]
    sig_items = stack[len(stack) - 1 - p - s:len(stack) - 1 - p]

    def sizes(total, count):
        return [520] * (count - 1) + [total - 520 * (count - 1)]

    if [len(x) for x in key_items] != sizes(P, p):
        raise Fail("PQ_ENCODING")
    if [len(x) for x in sig_items] != sizes(S + 1, s):
        raise Fail("PQ_ENCODING")
    key = b"".join(key_items)
    sig_run = b"".join(sig_items)
    if sha256(key) != commitment[1:]:
        raise Fail("PQ_PUBKEY")
    hash_type = sig_run[-1]
    if hash_type not in (0x01, 0x02, 0x03, 0x81, 0x82, 0x83):
        raise Fail("PQ_SIG")
    d = digest(spend.tx, spend.spent, spend.index, hash_type, script)
    if d is None:
        raise Fail("PQ_SIG")
    if not verify(name, key, sig_run[:S], d):
        raise Fail("PQ_SIG")


def eval_script(stack, script, spend):
    if len(script) > 10000:
        raise Fail("SCRIPT_SIZE")
    separator_run = False
    count = 0
    exec_stack = []          # one bool for each open OP_IF
    for op, data in parse_script(script):
        running = all(exec_stack)
        if data is not None and len(data) > 520:
            raise Fail("PUSH_SIZE")
        if op > 0x60:
            count += 1
            if count > 201:
                raise Fail("OP_COUNT")
        if op in (0x63, 0x64):               # OP_IF OP_NOTIF
            value = False
            if running:
                if not stack:
                    raise Fail("UNBALANCED_CONDITIONAL")
                value = truthy(stack.pop())
                if op == 0x64:
                    value = not value
            exec_stack.append(value)
            continue
        if op == 0x67:                       # OP_ELSE
            if not exec_stack:
                raise Fail("UNBALANCED_CONDITIONAL")
            exec_stack[-1] = not exec_stack[-1]
            continue
        if op == 0x68:                       # OP_ENDIF
            if not exec_stack:
                raise Fail("UNBALANCED_CONDITIONAL")
            exec_stack.pop()
            continue
        if not running:
            if op in (0x65, 0x66) or 0x7e <= op <= 0x81 or op in (0x83, 0x84, 0x85, 0x86, 0x8d, 0x8e, 0x95, 0x96, 0x97, 0x98, 0x99):
                raise Unsupported(op)        # opcodes that fail even where not run
            continue
        if data is not None:
            stack.append(data)
        elif op == 0x4f:
            stack.append(b"\x81")
        elif 0x51 <= op <= 0x60:
            stack.append(bytes([op - 0x50]))
        elif op == 0x61 or op in (0xb0, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb9):
            pass                             # OP_NOP and the NOPs with no rule here
        elif op == 0x69:                     # OP_VERIFY
            if not stack:
                raise Fail("INVALID_STACK_OPERATION")
            if not truthy(stack.pop()):
                raise Fail("VERIFY")
        elif op == 0x75:                     # OP_DROP
            if not stack:
                raise Fail("INVALID_STACK_OPERATION")
            stack.pop()
        elif op == 0x6d:                     # OP_2DROP
            if len(stack) < 2:
                raise Fail("INVALID_STACK_OPERATION")
            stack.pop()
            stack.pop()
        elif op == 0x76:                     # OP_DUP
            if not stack:
                raise Fail("INVALID_STACK_OPERATION")
            stack.append(stack[-1])
        elif op == 0xa9:                     # OP_HASH160
            if not stack:
                raise Fail("INVALID_STACK_OPERATION")
            stack.append(hash160(stack.pop()))
        elif op in (0x87, 0x88):             # OP_EQUAL OP_EQUALVERIFY
            if len(stack) < 2:
                raise Fail("INVALID_STACK_OPERATION")
            equal = stack.pop() == stack.pop()
            if op == 0x87:
                stack.append(b"\x01" if equal else b"")
            elif not equal:
                raise Fail("EQUALVERIFY")
        elif op == 0xab:                     # OP_CODESEPARATOR
            separator_run = True
        elif op == OP_CHECKSIGPQVERIFY:
            run_checksigpq(stack, script, separator_run, spend)
        else:
            raise Unsupported(op)
        if len(stack) > 1000:
            raise Fail("STACK_SIZE")
    if exec_stack:
        raise Fail("UNBALANCED_CONDITIONAL")


# ---------------------------------------------------------------- signature operations

WEIGHTS = {0x01: 1, 0x02: 20, 0x03: 3, 0x04: 16, 0x05: 8}     # both tables of "Algorithms"


def count_sigops(script, accurate, weights):
    """The count of "Signature operations", with the existing counts for the existing opcodes.
    weights None leaves OP_CHECKSIGPQVERIFY out, as where the rule is not active."""
    n = 0
    last_op = last_data = None
    for op, data in opcodes_until_error(script):
        if op in (0xac, 0xad):
            n += 1
        elif op in (0xae, 0xaf):
            n += last_op - 0x50 if accurate and last_op is not None and 0x51 <= last_op <= 0x60 else 20
        elif op == OP_CHECKSIGPQVERIFY and weights is not None:
            if last_op is not None and last_op <= 0x4e:
                if len(last_data) == 33 and last_data[0] in weights:
                    n += weights[last_data[0]]
            else:
                n += 20
        last_op, last_data = op, data
    return n


def input_sigops(script_sig, script_pubkey, weights):
    """What one input adds where the opcode is enforced: its scriptSig, its redeem script if the
    output is pay-to-script-hash, and otherwise the opcode alone in the scriptPubKey."""
    n = count_sigops(script_sig, False, weights)
    if is_p2sh(script_pubkey):
        try:
            ops = parse_script(script_sig)
        except Fail:
            return n
        if any(op > 0x60 for op, _ in ops):
            return n
        redeem = ops[-1][1] if ops and ops[-1][1] is not None else b""
        return n + count_sigops(redeem, True, weights)
    return n + count_sigops(script_pubkey, False, weights) - count_sigops(script_pubkey, False, None)


def is_p2sh(script):
    return len(script) == 23 and script[0] == 0xa9 and script[1] == 0x14 and script[22] == 0x87


def verify_input(tx, spent, index, falcon):
    """Input `index` of tx against the outputs the transaction spends. Raises Fail if refused."""
    spend = Spend(tx, spent, index, falcon)
    script_sig = tx[1][index][1]
    script_pubkey = spent[index][1]
    stack = []
    eval_script(stack, script_sig, spend)
    saved = list(stack)
    eval_script(stack, script_pubkey, spend)
    if not stack or not truthy(stack[-1]):
        raise Fail("EVAL_FALSE")
    redeem = None
    if is_p2sh(script_pubkey):
        if not push_only(script_sig):
            raise Fail("SIG_PUSHONLY")
        stack = saved
        redeem = stack.pop()
        eval_script(stack, redeem, spend)
        if not stack or not truthy(stack[-1]):
            raise Fail("EVAL_FALSE")
    # "The scriptSig"
    if has_opcode(script_pubkey, OP_CHECKSIGPQVERIFY) or (redeem is not None and has_opcode(redeem, OP_CHECKSIGPQVERIFY)):
        if not push_only(script_sig):
            raise Fail("SIG_PUSHONLY")
        if not shortest_pushes(script_sig):
            raise Fail("MINIMALDATA")
        if len(stack) != 1:
            raise Fail("CLEANSTACK")


def run_spend(tx_hex, spent, falcon, index=0):
    """'OK', or a name for the refusal. spent is [[amount, script hex], ...]."""
    try:
        tx = parse_tx(bytes.fromhex(tx_hex))
        outs = [(int(v), bytes.fromhex(s)) for v, s in spent]
        if len(outs) != len(tx[1]):
            raise ValueError("one spent output for each input")
        verify_input(tx, outs, index, falcon)
    except Fail as e:
        return e.args[0]
    return "OK"


def main():
    rows = [r for r in json.load(open(sys.argv[1])) if len(r) == 5]
    same = same_name = 0
    for label, flag, spent, tx_hex, want in rows:
        got = run_spend(tx_hex, spent, flag == "FALCON")
        agree = (got == "OK") == (want == "OK")
        same += agree
        same_name += got == want
        mark = "  " if got == want else ("~ " if agree else "!!")
        print("%s %-24s %-24s %s" % (mark, want, got, label))
    print("%d vectors, %d accepted in the file; accept or refuse agrees on %d, the name on %d"
          % (len(rows), sum(r[4] == "OK" for r in rows), same, same_name))
    return 0 if same == len(rows) else 1


if __name__ == "__main__":
    sys.exit(main())
