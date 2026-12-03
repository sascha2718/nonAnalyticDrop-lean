"""Small shared source checks; compiled Lean performs the semantic audits."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent


def sources():
    return sorted(p for p in ROOT.rglob("*.lean")
                  if not any(part.startswith(".") for part in p.relative_to(ROOT).parts))


def strip_comments(text):
    # Lean block comments can nest. Preserve newlines for useful diagnostics.
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(out)


def vocabulary(path):
    text = path.read_text()
    return text.split("-- BEGIN STATEMENT VOCABULARY\n", 1)[1].split(
        "-- END STATEMENT VOCABULARY", 1)[0]


def theorem_types(path):
    code = strip_comments(path.read_text())
    return {name: " ".join(statement.split())
            for name, statement in re.findall(
                r"^theorem\s+(\w+)\s+(.*?):=", code, re.M | re.S)}
