#!/usr/bin/env python3
"""Check project sources, excluding the shared packages and local build output."""

import re
from checks import ROOT, sources


def main():
    paths = sources()
    assert paths, "No Lean sources"
    for path in paths:
        rel = path.relative_to(ROOT)
        text = path.read_text()
        assert not path.is_symlink(), f"Source symlink: {rel}"
        assert text.splitlines()[0] == "module", f"Missing module header: {rel}"
        assert len(text.splitlines()) <= (1000 if rel.name == "Challenge.lean" else 10000), rel
        if rel.parts[0] != "tools":
            assert "@[expose] public section" in text, f"Missing public section: {rel}"
    library = ROOT / "SmoothDimensionDrop"
    modules = {p.stem: p for p in library.glob("*.lean")}
    modules["SmoothDimensionDrop"] = ROOT / "SmoothDimensionDrop.lean"
    visited = set()
    pending = ["SmoothDimensionDrop"]
    while pending:
        module = pending.pop()
        if module not in visited:
            visited.add(module)
            pending.extend(re.findall(r"^(?:public )?import SmoothDimensionDrop\.(\w+)",
                                      modules[module].read_text(), re.M))
    assert visited == modules.keys(), f"Library modules outside the axiom audit: {modules.keys() - visited}"
    print(f"PASS: headers and source layout for {len(paths)} Lean files")


if __name__ == "__main__":
    main()
