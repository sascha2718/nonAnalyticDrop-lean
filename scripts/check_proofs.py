#!/usr/bin/env python3
"""Audit transitive proof axioms. Incomplete proofs fail unless explicitly allowed.

`--allow-incomplete` is a development report, not proof acceptance. It never
whitelists sorryAx in the Comparator configuration.
"""

import argparse
import subprocess
from checks import ROOT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-incomplete", action="store_true")
    args = parser.parse_args()
    for command in (["lake", "build", "SmoothDimensionDrop", "Solution"],
                    ["lake", "env", "lean", "tools/AuditAxioms.lean"]):
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        if result.returncode:
            print(result.stdout + result.stderr)
            return result.returncode
    print(result.stdout, end="")
    if "OPEN " in result.stdout:
        if args.allow_incomplete:
            print("INCOMPLETE: development report only; no claim of a completed proof")
            return 0
        print("FAIL: unfinished proofs depend on sorryAx")
        return 1
    print("PASS: every project declaration uses only the permitted standard axioms")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
