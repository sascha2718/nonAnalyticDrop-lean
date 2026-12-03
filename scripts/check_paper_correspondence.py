#!/usr/bin/env python3
"""Check the manuscript fingerprint and recorded declarations, without changing either.

The manifest uses JSON syntax, a subset of YAML, to need no extra Python package.
"""

import hashlib
import json
import re
from checks import ROOT, theorem_types


def main():
    data = json.loads((ROOT / "paper-correspondence.yaml").read_text())
    sources = data["manuscript_files"]
    main_source = ROOT / "../smooth_dimension_drop.tex"
    reviewed = set()
    results = []
    def visit(path):
        path = path.resolve()
        if path in reviewed:
            return
        reviewed.add(path)
        source = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for kind, label, include in re.findall(
                r"\\begin\{(theorem|corollary|lemma)\}\s*\\label(?:\[[^\]]+\])?\{([^}]+)\}"
                r"|\\input\{([^}]+)\}", source):
            if include:
                visit(path.parent / (include if include.endswith(".tex") else include + ".tex"))
            else:
                results.append((kind, label))

    visit(main_source)
    assert reviewed == {(ROOT / name).resolve() for name in sources}, "Included manuscripts changed"
    for name, expected in sources.items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        assert actual == expected, f"Review changes in {name} before updating its fingerprint"
    assert results == [(e["kind"], e["label"]) for e in data["entries"]], "Numbered result list changed"
    config = json.loads((ROOT / "comparator-config.json").read_text())
    headlines = [entry for entry in data["entries"] if entry["headline"]]
    headlines += data["unnumbered_headlines"]
    assert [entry["lean"] for entry in headlines] == config["theorem_names"]
    challenge_types = theorem_types(ROOT / "Challenge.lean")
    library_types = theorem_types(ROOT / "SmoothDimensionDrop/Main.lean")
    for entry in headlines:
        short = entry["lean"].split(".")[-1]
        assert short in challenge_types and short in library_types, short
        assert challenge_types[short] == library_types[short], f"Library statement differs: {short}"
    print(f"PASS: {len(sources)} manuscript fingerprints; {len(headlines)} headlines; "
          f"{len(data['entries'])} numbered result entries")


if __name__ == "__main__":
    main()
