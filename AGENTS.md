# Lean working guide

This project formalises `../smooth_dimension_drop.tex`. Read `README.md`,
`paper-correspondence.yaml`, `docs/design.md` and `docs/roadmap.md` before extending it.

- The project is a separate local Git repository. Do not commit, push or publish
  unless requested.
- Lean and Mathlib are pinned to `v4.35.0-rc2`. `.lake/packages` links to the existing
  shared dependencies in `~/Documents/lean/mathematics_in_lean/.lake/packages`.
  Do not run `lake update`, replace the link, change the pins or edit shared packages.
- Every authored Lean source begins with `module`. Public library modules use
  `public import` and `@[expose] public section`.
- A library module imports the modules it uses itself and nothing else. No library module
  imports all of Mathlib. `Challenge.lean` and `Solution/Definitions.lean` have the same header.
- `Challenge.lean` contains only the vocabulary needed for the headline statements and
  those declarations with `sorry`. It imports Mathlib alone.
  Do not add helpers, proof bodies, intermediate results, reductions or audit code.
- Keep the marked statement vocabulary identical in `Challenge.lean`,
  `Solution/Definitions.lean` and `SmoothDimensionDrop/Defs.lean`. The latter has its
  own namespace. `Solution/Transport.lean` proves their definitional correspondence.
- `Solution.lean` repeats the headline types and applies the library.
  `SmoothDimensionDrop/Main.lean` states the same types in the library namespace. All proof
  infrastructure belongs to `SmoothDimensionDrop/` or internal `tools/`.
- No literature axioms have been authorised. Only `propext`, `Classical.choice`
  and `Quot.sound` are permitted. Falconer's implicit theorem and the positive-measure
  theorem of Angelevska, Käenmäki and Troscheit on the line are proved in the
  library. A future literature axiom needs explicit user agreement, a precise
  statement and citation, identical Challenge/Solution declarations, and an
  individual Comparator whitelist entry. Do not assume a downstream consequence in
  place of a cited theorem.
- Keep unfinished work visible. A successful Lean build with `sorry` is not a
  completed proof. Do not weaken the headline statement to hide dependencies.
- The modules listed in `docs/design.md` share their interfaces with their callers.
  Change one only together with every module that uses it.
- Helper declarations of a module live in a namespace of that module, for example
  `SmoothDimensionDrop.Covers`, so that modules do not clash when imported together.
- The supports `U n` of Section 3 are indexed from zero: `U n` is the set `U_{n+1}` of the
  article. The prescribed-dimension construction is stated for the linear map `x ↦ x/3 + 1/3`.
  It uses finite rounds, a fixed number of copies, and a number of cutoffs that can increase at
  every round.
- Keep source correspondence and proof status up to date. Changes to the manuscript
  fingerprint require review of the corresponding statements.
- Never compile or regenerate the manuscript here. The TeX source is read-only
  input; the global editor-autocompile agreement continues to apply.

Checks from this directory:

```sh
lake build SmoothDimensionDrop Challenge Solution
python3 -B scripts/check_module_headers.py
python3 -B scripts/check_paper_correspondence.py
python3 -B scripts/check_challenge_vocabulary.py
python3 -B scripts/check_proofs.py --allow-incomplete
```

Completion requires `python3 -B scripts/check_proofs.py` without the development
flag and a successful Comparator audit.
