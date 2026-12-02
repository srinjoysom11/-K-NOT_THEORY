#!/usr/bin/env python3
"""Run the volunteer command line:  python3 -I research/exact/volunteer/py/vol_cli.py <command> ...

The workflows use this file.  Under -I the script's directory is not on sys.path, so it is added here.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from volunteer.cli import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main())
