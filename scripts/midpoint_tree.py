"""Inspect a preorder cover or turn one subtree into a Lean proof obligation.

All decoded hints are untrusted. Only a successful Lean check proves the
result on the selected box. A path is a word in 0 (left) and 1 (right).
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def scan(tree, start=0):
    pending = [0]
    pos = start
    deepest = 0
    counts = Counter()
    while pending:
        depth = pending.pop()
        if pos == len(tree) or depth > 110:
            raise ValueError("truncated or over-deep tree")
        op = tree[pos]
        pos += 1
        if op < 5:
            pending.extend((depth + 1, depth + 1))
        elif op <= 16:
            counts[op] += 1
            deepest = max(deepest, depth)
        else:
            raise ValueError(f"invalid opcode {op} at byte {pos-1}")
    return pos, deepest, counts


def select(tree, path):
    pos = 0
    axes = []
    for step in path:
        if step not in "01" or tree[pos] >= 5:
            raise ValueError("invalid path or step beyond a leaf")
        axes.append(tree[pos])
        pos += 1
        if step == "1":
            pos = scan(tree, pos)[0]
    end, depth, counts = scan(tree, pos)
    return axes, tree[pos:end], depth, counts


def emit(axes, path, data, depth, wide=False):
    # Derive the box in Lean from the actual root, axes and path.
    print("import Protect4.WideFast" if wide else "import Protect4.MidpointReplay")
    print("open Protect4 Protect4.Midpoint.High" if wide else "open Protect4 Protect4.Midpoint")
    bulk = "WideBulk" if wide else "Bulk"
    verify = "Fast.verify 10" if wide else "Bulk.verify check"
    covered = "Fast.covered" if wide else "covered_of_verify"
    print("namespace Selected")
    print(f"def box := {bulk}.shardBox {axes} root {int(path or '0', 2)}")
    print("def hints : ByteArray := ⟨#[")
    for i in range(0, len(data), 64):
        tail = "," if i + 64 < len(data) else ""
        print("  " + ",".join(map(str, data[i:i+64])) + tail)
    print("]⟩")
    print("set_option maxHeartbeats 0 in")
    print("set_option maxRecDepth 100000 in")
    print(f"theorem verified : {verify} hints {depth+1} box = true := by")
    print("  decide +kernel")
    print(f"theorem covered : ∀ z, box.Mem z → Covered z := {covered} verified")
    print("end Selected")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--path", default="")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--wide", action="store_true", help="emit an 80-bit Lean proof with up to ten extra splits")
    args = parser.parse_args()
    data = args.tree.read_bytes()
    if scan(data)[0] != len(data):
        parser.error("trailing data")
    axes, subtree, depth, counts = select(data, args.path)
    if args.lean or args.wide:
        emit(axes, args.path, subtree, depth, args.wide)
    else:
        print("bytes", len(subtree), "leaves", counts.total(), "depth", depth)
        for tag, number in sorted(counts.items()):
            print("tag", tag, "count", number)


if __name__ == "__main__":
    main()
