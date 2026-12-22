#!/usr/bin/env python3
"""A sender and a scanner for silent payments over P2PKH, written from the text of
dip-xanimo-silent-payments (rules 1 to 6 of its specification) and from BIP352 where that
text leaves the BIP unchanged. It shares no code with the reference branch.

usage: spcheck.py bip352_p2pkh_vectors.json

For each vector it reads the inputs, finds the eligible keys and the smallest outpoint, and
compares the sum, the input hash and the shared secret with the file. It then pays the
addresses the file's outputs name, as a sender holding the input keys, and compares each
script, and scans those scripts as the receiver holding the scan key, the spend key and the
labels, and compares each key, tweak and label.

This file is licensed under the 2-clause BSD license.
"""
import hashlib
import json
import sys

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % P == 0:
            return None
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return x, (lam * (a[0] - x) - a[1]) % P


def mul(k, pt):
    """k times pt, by doubling and adding in Jacobian coordinates."""
    if pt is None or k % N == 0:
        return None
    k %= N
    x, y = pt
    X, Y, Z = 0, 1, 0                   # the point at infinity
    for bit in bin(k)[2:]:
        if Z:                           # double
            S = 4 * X * Y * Y % P
            M = 3 * X * X % P
            X2 = (M * M - 2 * S) % P
            Y, Z = (M * (S - X2) - 8 * pow(Y, 4, P)) % P, 2 * Y * Z % P
            X = X2
        if bit == "1":                  # add the affine point
            if not Z:
                X, Y, Z = x, y, 1
                continue
            Z2 = Z * Z % P
            U2, S2 = x * Z2 % P, y * Z2 * Z % P
            H, R = (U2 - X) % P, (S2 - Y) % P
            if H == 0:
                if R:
                    X, Y, Z = 0, 1, 0
                    continue
                S = 4 * X * Y * Y % P   # the same point: double
                M = 3 * X * X % P
                X2 = (M * M - 2 * S) % P
                Y, Z = (M * (S - X2) - 8 * pow(Y, 4, P)) % P, 2 * Y * Z % P
                X = X2
                continue
            H2 = H * H % P
            X3 = (R * R - H2 * H - 2 * X * H2) % P
            Y, Z = (R * (X * H2 - X3) - Y * H2 * H) % P, Z * H % P
            X = X3
    if not Z:
        return None
    zi = pow(Z, P - 2, P)
    return X * zi * zi % P, Y * zi * zi * zi % P


def ser(pt):
    return bytes([2 + (pt[1] & 1)]) + pt[0].to_bytes(32, "big")


def parse(b):
    """A 33-byte compressed key with prefix 02 or 03, or None."""
    if len(b) != 33 or b[0] not in (2, 3):
        return None
    x = int.from_bytes(b[1:], "big")
    if x >= P:
        return None
    y = pow((pow(x, 3, P) + 7) % P, (P + 1) // 4, P)
    if (y * y - pow(x, 3, P) - 7) % P:
        return None
    return x, (y if (y & 1) == (b[0] & 1) else P - y)


def sha256(b):
    return hashlib.sha256(b).digest()


def hash160(b):
    return hashlib.new("ripemd160", sha256(b)).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def p2pkh(pt):
    return b"\x76\xa9\x14" + hash160(ser(pt)) + b"\x88\xac"


# ------------------------------------------------------------------- address (rule 6)

CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"


def polymod(values):
    chk = 1
    for v in values:
        top = chk >> 25
        chk = (chk & 0x1ffffff) << 5 ^ v
        for i, g in enumerate((0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)):
            if (top >> i) & 1:
                chk ^= g
    return chk


def hrp_expand(hrp):
    return [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]


def bits(data, frm, to, pad):
    acc = n = 0
    out = []
    for v in data:
        acc = (acc << frm) | v
        n += frm
        while n >= to:
            n -= to
            out.append((acc >> n) & ((1 << to) - 1))
    if pad and n:
        out.append((acc << (to - n)) & ((1 << to) - 1))
    return out


def decode_address(s, hrp="dsp"):
    """(B_scan, B_m) of an address: bech32m, one version character, 66 bytes."""
    assert len(s) <= 1023 and s.lower() == s
    pos = s.rindex("1")
    assert s[:pos] == hrp
    data = [CHARSET.index(c) for c in s[pos + 1:]]
    assert polymod(hrp_expand(hrp) + data) == 0x2bc830a3
    version, payload = data[0], bytes(bits(data[1:-6], 5, 8, False))
    assert version != 31
    assert len(payload) == 66 if version == 0 else len(payload) >= 66
    return parse(payload[:33]), parse(payload[33:66])


def encode_address(scan, spend, hrp="dsp"):
    data = [0] + bits(ser(scan) + ser(spend), 8, 5, True)
    mod = polymod(hrp_expand(hrp) + data + [0] * 6) ^ 0x2bc830a3
    return hrp + "1" + "".join(CHARSET[d] for d in data + [(mod >> 5 * (5 - i)) & 31 for i in range(6)])


# ------------------------------------------------------------------- inputs (rules 2 and 3)

def pushes(script):
    """The data of every push in a script, as far as it parses."""
    out, i = [], 0
    while i < len(script):
        op = script[i]
        i += 1
        if op <= 0x4e:
            if op < 0x4c:
                n = op
            else:
                w = {0x4c: 1, 0x4d: 2, 0x4e: 4}[op]
                if i + w > len(script):
                    break
                n = int.from_bytes(script[i:i + w], "little")
                i += w
            if i + n > len(script):
                break
            out.append(script[i:i + n])
            i += n
    return out


def input_key(script_sig, prevout_script):
    """The key an input reveals, or None where it is not eligible."""
    s = prevout_script
    if not (len(s) == 25 and s[:3] == b"\x76\xa9\x14" and s[23:] == b"\x88\xac"):
        return None
    for item in pushes(script_sig):
        if hash160(item) == s[3:23]:
            return parse(item)          # None for an uncompressed or hybrid key
    return None


def outpoint(vin):
    return bytes.fromhex(vin["txid"])[::-1] + vin["vout"].to_bytes(4, "little")


def summary(vins):
    """(A, input_hash), or None where the transaction carries no payment."""
    a = None
    seen = False
    for vin in vins:
        key = input_key(bytes.fromhex(vin["script_sig"]), bytes.fromhex(vin["prevout_script"]))
        if key is not None:
            a = add(a, key)
            seen = True
    if not seen or a is None:
        return None
    smallest = min(outpoint(v) for v in vins)
    return a, int.from_bytes(tagged("BIP0352/Inputs", smallest + ser(a)), "big")


# ------------------------------------------------------------------- sender and receiver

def t_k(secret, k):
    return int.from_bytes(tagged("BIP0352/SharedSecret", ser(secret) + k.to_bytes(4, "big")), "big")


def send(vins, recipients):
    """The script for each recipient (B_scan, B_m), in the order given."""
    keys = []
    for vin in vins:
        key = input_key(bytes.fromhex(vin["script_sig"]), bytes.fromhex(vin["prevout_script"]))
        if key is not None:
            d = int(vin["private_key"], 16)
            assert mul(d, G) == key, "the private key given is not the key the input reveals"
            keys.append(d)
    a = sum(keys) % N
    got = summary(vins)
    if got is None or a == 0:
        return None
    assert mul(a, G) == got[0]
    counts, out = {}, []
    for scan, spend in recipients:
        k = counts.get(scan, 0)
        counts[scan] = k + 1
        assert k < 2323
        secret = mul(got[1] * a % N, scan)
        out.append(p2pkh(add(spend, mul(t_k(secret, k), G))))
    return out


def label_tweak(scan_priv, m):
    return int.from_bytes(tagged("BIP0352/Label", scan_priv.to_bytes(32, "big") + m.to_bytes(4, "big")), "big")


def scan(vins, scripts, scan_priv, spend_pub, labels):
    """[(vout, output key, tweak, label or None)] in increasing k. Label 0 is always held."""
    got = summary(vins)
    if got is None:
        return []
    secret = mul(got[1] * scan_priv % N, got[0])
    held = [(None, 0)] + [(m, label_tweak(scan_priv, m)) for m in sorted(set([0] + list(labels)))]
    found, taken, k = [], set(), 0
    while k < 2323:
        t = t_k(secret, k)
        base = add(spend_pub, mul(t, G))
        hit = None
        for m, lt in held:
            cand = base if m is None else add(base, mul(lt, G))
            if cand is None:
                continue
            script = p2pkh(cand)
            for n, s in enumerate(scripts):
                if n not in taken and s == script:
                    hit = (n, cand, (t + lt) % N, m)
                    break
            if hit:
                break
        if not hit:
            break
        taken.add(hit[0])
        found.append(hit)
        k += 1
    return found


# ------------------------------------------------------------------- the vectors

def main():
    vectors = json.load(open(sys.argv[1]))
    checks = bad = 0

    def same(what, a, b, comment):
        nonlocal checks, bad
        checks += 1
        if a != b:
            bad += 1
            print("differs: %s in \"%s\"\n   here %s\n   file %s" % (what, comment, a, b))

    for v in vectors:
        g, e, c = v["given"], v["expected"], v["comment"]
        got = summary(g["vin"])
        same("eligible", got is not None, e["eligible"], c)
        if got is None:
            same("outputs of a transaction that carries none", [], e.get("outputs", []), c)
            continue
        a, input_hash = got
        same("input_pubkey_sum", ser(a).hex(), e["input_pubkey_sum"], c)
        same("input_hash", "%064x" % input_hash, e["input_hash"], c)
        scan_priv, spend_priv = int(g["scan_priv_key"], 16), int(g["spend_priv_key"], 16)
        spend_pub = mul(spend_priv, G)
        same("shared_secret", ser(mul(input_hash * scan_priv % N, a)).hex(), e["shared_secret"], c)
        if "input_privkey_sum" in e:
            total = sum(int(i["private_key"], 16) for i in g["vin"]
                        if input_key(bytes.fromhex(i["script_sig"]), bytes.fromhex(i["prevout_script"])) is not None) % N
            same("input_privkey_sum", "%064x" % total, e["input_privkey_sum"], c)
        # the addresses the file lists are this receiver's: unlabelled, then one for each label
        mine = [encode_address(mul(scan_priv, G), spend_pub)]
        for m in g["labels"]:
            mine.append(encode_address(mul(scan_priv, G), add(spend_pub, mul(label_tweak(scan_priv, m), G))))
        for addr in e.get("addresses", []):
            same("address is one this receiver gives out", addr in mine or addr == encode_address(mul(scan_priv, G), add(spend_pub, mul(label_tweak(scan_priv, 0), G))), True, c)
        outs = sorted(e["outputs"], key=lambda o: o["index"])
        scripts = send(g["vin"], [decode_address(o["address"]) for o in outs])
        same("scripts a sender makes", [s.hex() for s in scripts], [o["script"] for o in outs], c)
        found = scan(g["vin"], [bytes.fromhex(o["script"]) for o in outs], scan_priv, spend_pub, g["labels"])
        same("outputs found", sorted(outs[n]["index"] for n, _, _, _ in found), [o["index"] for o in outs], c)
        for n, key, tweak, m in found:
            o = outs[n]
            same("output_pubkey", ser(key).hex(), o["output_pubkey"], c)
            same("priv_key_tweak", "%064x" % tweak, o["priv_key_tweak"], c)
            same("label", m, o["label"], c)
            same("the tweak spends the output", mul((spend_priv + tweak) % N, G), key, c)
    print("%d vectors, %d comparisons, %d differ" % (len(vectors), checks, bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
