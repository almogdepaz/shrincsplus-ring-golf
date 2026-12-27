#!/usr/bin/env python3
"""Print every non-private declaration (name and statement up to `:=`) of the given Lean files."""
import re, sys
for path in sys.argv[1:]:
    txt = open(path).read()
    for m in re.finditer(r"^(theorem|def|abbrev|structure|inductive|instance) (\S+)(.*?):=", txt, re.M | re.S):
        stmt = " ".join(m.group(3).split())
        print(m.group(1), m.group(2), stmt)
