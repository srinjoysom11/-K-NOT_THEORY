"""Extract the targets (name, bound L) from L42/Targets.lean, in order, as JSON.
usage: python3 targets.py path/to/L42/Targets.lean > targets.json"""
import json, re, sys
src = open(sys.argv[1], encoding="utf-8").read()
body = src[src.index("def targets"):src.index("def rcMain")]
targets = [{"name": n, "L": int(l)} for n, l in re.findall(r'⟨"([^"]+)",\s*(\d+),', body)]
parts_src = src[src.index("def rcMain"):]
print(json.dumps({"targets": targets}, indent=1))
