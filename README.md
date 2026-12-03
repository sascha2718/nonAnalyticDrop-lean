# Arbitrary dimension drop of self-conformal attractors in the line

Lean project for the note [smooth_dimension_drop.tex](../smooth_dimension_drop.tex).

[Challenge.lean](Challenge.lean) states three results with problem holes.
[Solution.lean](Solution.lean) repeats the statements and applies the library.

| Article | Lean | Statement |
| --- | --- | --- |
| Theorem 1.2 | `Challenge.dimension_drop_extension` | A strongly separated system of C^(1+α) contractions of [0,1] whose attractor K' has Hausdorff dimension s ∈ (0,1) extends, for every t₀ > s and ε > 0, by finitely many maps f_v + b with b smooth and of C¹ size at most ε. The extended system has no exact overlaps on its attractor K ⊇ K', the dimension t of K satisfies s < t < min{s + ε, 1, t₀} and H^t(K) = 0, and the pressure vanishes at a point of (t₀, t₀ + ε). |
| Corollary 1.3 | `Challenge.approximate_dimension` | For 0 < s < 1, t₀ > s and ε > 0 there is a finite system of smooth contractions without exact overlaps whose attractor has Hausdorff dimension in (s, s + ε) and whose pressure vanishes at a point of (t₀, t₀ + ε). |
| Introduction, prescribed dimensions | `Challenge.prescribed_dimension_drop` | For 0 < s < 1 and t₀ > s there is a finite system of smooth contractions without exact overlaps whose attractor has Hausdorff dimension s, zero s-dimensional Hausdorff measure, and pressure zero t₀. |

Theorem 1.2 is proved as in the article: Lemma 2.1, the bump construction of Section 3.1 and
Lemma 3.1 have their own Lean statements. The article cites Theorem 4.3 of Angelevska,
Käenmäki and Troscheit for H^t(K) = 0. The library proves the statement used there for systems
on the line, so no literature axiom is needed. Corollary 1.3 applies Theorem 1.2 to a linear
Cantor set.

The prescribed dimensions follow from `SmoothDimensionDrop.prescribed_dimensions`, which extends
any system with the open set condition to one with prescribed dimension and pressure zero by
tuning finitely many translation parameters of the new maps at every round. It is applied to a
one-map linear system.

The [statement correspondence](docs/correspondence.md) compares the article with the Lean
formulations. The [proof roadmap](docs/roadmap.md) links each part of the arguments to its Lean
declaration, and the [library layout](docs/design.md) lists the modules.

`SmoothDimensionDrop.dimension_drop` in
[ThreeMapExample.lean](SmoothDimensionDrop/ThreeMapExample.lean) is an explicit three-map
instance of the construction of Section 3 with numerical bounds.

## Verification

The pinned Lean and Mathlib version is `v4.35.0-rc2`. The existing shared dependencies are linked
under `.lake/packages`. From this directory run

```sh
lake build SmoothDimensionDrop Challenge Solution
python3 -B scripts/check_module_headers.py
python3 -B scripts/check_paper_correspondence.py
python3 -B scripts/check_challenge_vocabulary.py
python3 -B scripts/check_proofs.py
```

The last command rejects any transitive use of `sorryAx`. The development report is available
with `--allow-incomplete`. The local kernel comparison is `./comparator-audit.sh --local-unsandboxed`.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
