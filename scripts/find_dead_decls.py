#!/usr/bin/env python3
"""Find Lean declarations that are never referenced anywhere in the repo."""
import os, re, subprocess, sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "Protect4")

decl_re = re.compile(
    r'^(?:private\s+|protected\s+|noncomputable\s+|@[a-zA-Z0-9_.\[\] ]+\s+)*'
    r'(?:theorem|lemma|def|structure|abbrev|inductive)\s+([A-Za-z_][A-Za-z0-9_\'.]*)')

decls = []  # (file, lineno, kind, name)
for dirpath, _, files in os.walk(SRC):
    for fn in sorted(files):
        if not fn.endswith(".lean"):
            continue
        path = os.path.join(dirpath, fn)
        rel = os.path.relpath(path, ROOT)
        with open(path) as f:
            for i, line in enumerate(f, 1):
                m = decl_re.match(line)
                if m:
                    kind = re.match(r'.*?\b(theorem|lemma|def|structure|abbrev|inductive)\b', line).group(1)
                    decls.append((rel, i, kind, m.group(1)))

# short name -> list of decls (collision detection)
by_short = defaultdict(list)
for d in decls:
    by_short[d[3].split(".")[-1]].append(d)

# read all file contents once
contents = {}
for dirpath, _, files in os.walk(SRC):
    for fn in files:
        if fn.endswith(".lean"):
            p = os.path.join(dirpath, fn)
            with open(p) as f:
                contents[os.path.relpath(p, ROOT)] = f.read()
root_file = os.path.join(ROOT, "Protect4.lean")
with open(root_file) as f:
    contents["Protect4.lean"] = f.read()

def count_refs(short, exclude_decl_lines):
    total = 0
    for rel, text in contents.items():
        if rel == "Protect4.lean":
            continue
        for m in re.finditer(r"\b%s\b" % re.escape(short), text):
            total += 1
    return total

candidates = []
for short, ds in by_short.items():
    if len(ds) > 1:
        continue  # ambiguous short name
    rel, lineno, kind, name = ds[0]
    text = contents[rel]
    lines = text.split("\n")
    # count occurrences in declaring file excluding the declaration line itself
    occ = 0
    for i, line in enumerate(lines, 1):
        if i == lineno:
            continue
        occ += len(re.findall(r"\b%s\b" % re.escape(short), line))
    # count occurrences in other files
    occ_other = 0
    for rel2, text2 in contents.items():
        if rel2 == rel or rel2 == "Protect4.lean":
            continue
        occ_other += len(re.findall(r"\b%s\b" % re.escape(short), text2))
    if occ == 0 and occ_other == 0:
        candidates.append((rel, lineno, kind, name))

for rel, lineno, kind, name in sorted(candidates):
    print(f"{rel}:{lineno}: {kind} {name}")
print(f"\n# total decls: {len(decls)}, unused candidates: {len(candidates)}", file=sys.stderr)
