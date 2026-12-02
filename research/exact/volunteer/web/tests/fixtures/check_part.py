"""Run agent P's checks.check_part on one part (used by mock.test.mjs and e2e.cjs).

usage: python3 -I check_part.py PY_DIR < input.json
input.json = {"campaign": {...campaign.json fields...}, "part": {...}, "R": int}
stdout: {"errors": [...], "ok_false": [[R, target], ...]}; exit 0 if there are no errors, else 1.
"""
import dataclasses
import json
import sys

sys.path.insert(0, sys.argv[1])
from volunteer.campaign import Campaign  # noqa: E402
from volunteer.checks import check_part  # noqa: E402
from volunteer.formats import PartResult  # noqa: E402

data = json.load(sys.stdin)
fields = {f.name for f in dataclasses.fields(Campaign)}
campaign = Campaign(**{k: v for k, v in data["campaign"].items() if k in fields})
errors, ok_false = check_part(PartResult.from_json(data["part"]), campaign, int(data["R"]))
print(json.dumps({"errors": errors, "ok_false": [list(x) for x in ok_false]}))
sys.exit(1 if errors else 0)
