"""Open a sealed envelope with agent P's crypto.open_envelope (used by the tests).

usage: python3 -I open_envelope.py PY_DIR PRIV_JWK_FILE ENVELOPE_FILE
stdout: {"campaign": C, "submission": {...}}; exit 0.
On a SealError: message on stderr, exit 2.
"""
import json
import sys

sys.path.insert(0, sys.argv[1])
from volunteer.crypto import SealError, open_envelope  # noqa: E402

with open(sys.argv[2], encoding="utf-8") as f:
    priv = json.load(f)
with open(sys.argv[3], encoding="utf-8") as f:
    text = f.read()
try:
    campaign, submission = open_envelope(priv, text)
except SealError as e:
    print(f"SealError: {e}", file=sys.stderr)
    sys.exit(2)
print(json.dumps({"campaign": campaign, "submission": submission}))
