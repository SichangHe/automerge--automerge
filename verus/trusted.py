#!/usr/bin/env python3
"""List what is trusted (not proved): every `external_body`, `assume`, `admit`, `assume_specification` and `axiom` item.

usage: trusted.py [DIR]     DIR defaults to this directory. Prints one line per item, then the counts.
"""
import glob, os, re, sys
d = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
fns, types = [], []
for p in sorted(glob.glob(os.path.join(d, "*.rs"))):
    ls = [re.sub(r"//.*", "", l) for l in open(p).read().splitlines()]
    owner = ""
    for i, l in enumerate(ls):
        m = re.match(r"impl(?:<.*?>)? (?:\w+ for )?(\w+)", l)
        if m: owner = m.group(1) + "::"
        elif re.match(r"\}", l): owner = ""
        if re.search(r"external_body|external_fn_specification|assume_specification|\baxiom fn\b", l):
            for k in range(i, i + 6):
                t = re.search(r"\b(fn|struct|enum)\s+(\w+)", ls[k])
                if t: break
            ind = owner if ls[i].startswith(" ") else ""
            (fns if t.group(1) == "fn" else types).append(f"{os.path.basename(p)}:{k+1} {ind}{t.group(2)}")
        if re.search(r"\b(assume|admit)\s*\(", l): fns.append(f"{os.path.basename(p)}:{i+1} ASSUME/ADMIT")
print("\n".join(["fn   " + x for x in fns] + ["type " + x for x in types]))
print(f"trusted functions: {len(fns)}   trusted types: {len(types)}")
