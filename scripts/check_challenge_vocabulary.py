#!/usr/bin/env python3
"""Check minimal Challenge contents and traverse compiled type dependencies.

This is a consistency audit, not a proof of fidelity to the manuscript.
Run `lake build Challenge Solution` first.
"""

import json
import re
import subprocess
from checks import ROOT, strip_comments, theorem_types, vocabulary


def main():
    config = json.loads((ROOT / "comparator-config.json").read_text())
    expected = [name.removeprefix("Challenge.") for name in config["theorem_names"]]
    challenge = ROOT / "Challenge.lean"
    code = strip_comments(challenge.read_text())
    imports = re.findall(r"^(?:public )?import (\S+)", code, re.M)
    assert imports and all(i.startswith("Mathlib.") or i == "Mathlib" for i in imports), imports
    assert not re.search(r"\b(axiom|opaque|lemma|instance)\b", code), "Unexpected Challenge declaration"
    types = theorem_types(challenge)
    assert list(types) == expected, f"Headline declarations: {list(types)}"
    assert types == theorem_types(ROOT / "Solution.lean"), "Challenge/Solution type text differs"
    holes = re.findall(r"^theorem\s+\w+\s+.*?:=\s*by\s+sorry(?=\s*(?:theorem|end|$))",
                       code, re.M | re.S)
    assert len(holes) == len(expected), "Every headline must have only a sorry body"
    # Guard against the multi-line matcher swallowing a proof body of an earlier theorem.
    for block in re.split(r"(?m)^theorem\s+", code)[1:]:
        body = block.split(":=", 1)[1].split("end Challenge", 1)[0].strip()
        assert body == "by\n  sorry", "Challenge contains a non-hole proof body"
    vocab = vocabulary(challenge)
    for rel in ("Solution/Definitions.lean", "SmoothDimensionDrop/Defs.lean"):
        assert vocabulary(ROOT / rel) == vocab, f"Statement vocabulary differs: {rel}"
    assert not re.search(r"\b(sorry|admit|by)\b", strip_comments(vocab)), "Proof in vocabulary"
    definitions = re.findall(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive|class)\s+(\w+)",
                             strip_comments(vocab), re.M)
    all_defs = re.findall(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive|class)\s+(\w+)",
                          code, re.M)
    assert definitions == all_defs, "Definition outside the statement vocabulary"
    result = subprocess.run(["lake", "env", "lean", "tools/AuditVocabulary.lean"],
                            cwd=ROOT, text=True, capture_output=True)
    assert result.returncode == 0, result.stdout + result.stderr
    needed = set(re.findall(r"NEEDED Challenge\.(\S+)", result.stdout))
    assert set(definitions) <= needed, f"Unused definitions: {set(definitions) - needed}"
    print(f"PASS: {len(expected)} headline holes; all {len(definitions)} definitions are needed; "
          "Challenge, Solution and library vocabulary agree")
    for name in config["theorem_names"]:
        print(f"  {name}")


if __name__ == "__main__":
    main()
