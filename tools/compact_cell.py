#!/usr/bin/env python3
"""Command-line form of `generators/CompactCell.py` for one Product cell.

Usage: compact_cell.py SRC_DIR OUT_DIR LABEL   (LABEL like 9_16)

Reads `Uniform2752FinalPProductCell<LABEL>Step*.lean` from SRC_DIR (uncompacted, as the generator
emitted them before compaction) and writes their compact form to OUT_DIR.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "generators"))
import CompactCell  # noqa: E402


def main():
    src, dst, label = sys.argv[1:4]
    os.makedirs(dst, exist_ok=True)
    prefix = f"Uniform2752FinalPProductCell{label}Step"
    files = sorted(f for f in os.listdir(src) if f.startswith(prefix) and f.endswith(".lean"))
    texts = {f[:-len(".lean")]: open(os.path.join(src, f)).read() for f in files}
    total_old = total_new = 0
    for name, new in CompactCell.compact_cell_texts(texts).items():
        open(os.path.join(dst, name + ".lean"), "w").write(new)
        old = texts[name]
        total_old += len(old.encode())
        total_new += len(new.encode())
        print(f"{name}.lean: {len(old.encode())} -> {len(new.encode())}")
    print(f"total: {total_old} -> {total_new}")


if __name__ == "__main__":
    main()
