# Statement correspondence

The comparison uses `smooth_dimension_drop.tex` at `saved/arxiv-v1` (paper commit `d676b2f`).
The table lists the four labelled results and the remark with Lean counterparts.
The correspondence checker verifies the list of labelled results, the source
fingerprint and that the library states each headline with the type given in `Challenge.lean`.

| Article | Lean |
| --- | --- |
| Theorem 1.2 (`thm:main`) | `Challenge.dimension_drop_extension` |
| Corollary 1.3 (`cor:approximate-dimension`) | `Challenge.approximate_dimension` |
| Remark 1.6 (prescribed dimension `s` and pressure zero `t₀`) | `Challenge.prescribed_dimension_drop` |
| Lemma 2.1 (`thm:repeated-word-pressure`) | `SmoothDimensionDrop.RepeatedWordPressure.repeated_word_pressure` |
| Lemma 3.1 (`thm:dimension-upper-bound`) | `SmoothDimensionDrop.SparseCover.hausdorffMeasure_eq_zero` |

## Theorem 1.2

| Manuscript | Lean formulation |
| --- | --- |
| Finite system `Φ'` of strict C^(1+α) contractions of [0,1] with nowhere vanishing derivatives | `ι` with `[Fintype ι] [Nonempty ι]`, `0 < α ≤ 1`, and `RegularBranch α (f i)` on `I = Set.Icc 0 1`, using `derivWithin` at both endpoints |
| Strong separation condition | `StrongSeparation f K'`: the sets `f i '' K'` are pairwise disjoint |
| Attractor `K'` of Hausdorff dimension `s ∈ (0,1)` | `IsAttractor f K'`, `dimH K' = ENNReal.ofReal s`, `0 < s`, `s < 1` |
| Finite self-conformal system `Φ ⊃ Φ'` with attractor `K` | `g : Fin M → ℝ → ℝ` with `RegularBranch α (g j)` and `IsAttractor (Sum.elim f g) K` |
| (1) `K' ⊂ K`, no exact overlaps on `K` | `K' ⊆ K` and `¬ HasExactOverlap (Sum.elim f g) K`, which compares all distinct finite lists on `K`, including words of unequal lengths and the empty word |
| (2) `t = dim_H K` with `s < t < min {s + ε, 1, t₀}` and `H^t(K) = 0` | `dimH K = ENNReal.ofReal t`, `s < t`, `t < min (s + ε) (min 1 t₀)`, `Measure.hausdorffMeasure t K = 0` |
| (3) The zero of the pressure lies in `(t₀, t₀ + ε)` | `t₀ < p`, `p < t₀ + ε`, `IntervalPressure (Sum.elim f g) p 0` |
| (4) The added maps are smooth perturbations of a single concatenation | One nonempty word `v`, and for every `j` a function `b` with `ContDiff ℝ ∞ b`, `|b x| ≤ ε`, `|deriv b x| ≤ ε` for all `x`, and `g j x = wordMap f v x + b x` on `I` |

Maps are represented by real functions and all regularity, equality and size requirements on
the generators concern their restrictions to `I`. `IntervalPressure f t p` is the limit of
`log Z_n(t) / n` for the partition sums of the Lipschitz constants of the word maps on `I`,
which are the suprema of the absolute derivatives. The zero of the pressure is unique by
`PressureFunction.pressure_strictAnti`.

## Lemmas 2.1 and 3.1

Lemma 2.1 is stated for copies `g_1, …, g_m` that are `C¹` contractions of `I`
(`C1Contraction`: a `C¹` map of `I` into itself with Lipschitz constant below one) with
`|g_j - f_v| ≤ δ` and `|g_j' - f_v'| ≤ δ` on `I`. The hypothesis `P(t₀) < 0` is
`IntervalPressure f t₀ p₀` with `p₀ < 0`. The union in the manuscript denotes an indexed
family. Lean uses the alphabet `ι ⊕ Fin m`, so even when all the copies equal `f_v`, each label
contributes separately to the partition sum. Equation (2.3) uses precisely this multiplicity.

The sets `U_n` of Section 3 are indexed from zero in Lean. The bounds `diam U_n ≤ exp (-n²)` and
the excluded returns `1 ≤ |h| < 2^n L` read `exp (-(n+1)²)` and `2^(n+1) * L` for `U n`.

Lemma 3.1 fixes `L` before the construction. Its Lean statement takes a partition sum of the
original system below `1/4` at the exponent `q`, which exists for `q > s` by
`StrongSep.exists_partition_lt`, and yields `L ≥ 2` such that `H^q(K) = 0` for every system
extended by regular branches that coincide with `f_v` outside sets `U n` with the diameter bound
and without the excluded returns. The Lean declaration takes the word `v` before asserting the
existence of `L`. The explicit choice of `L` in the proof is uniform in `v`, as required
in the paper.

## Proof details

The article enumerates the pairs of words by length, so that the two words of a pair that agree
on `K'` begin with different letters. In `Bumps.StepProperty` the common prefix of the two words
is removed by injectivity, and `Bumps.exists_limit` uses an arbitrary enumeration of the pairs.

At step `n ≥ 1` the paper bounds the perturbation in `C^n` by `exp(-n³)`. Lean uses
`exp(-n²)` and at most half the remaining budget. For each fixed derivative order the resulting
tail is summable. Both constructions give smooth limits and the support diameter bound
`exp(-n²)` used in Lemma 3.1.

The choice of the point `x` in Section 3.1 uses that each of the finitely many excluded
coincidences holds for at most one point of `K'`, since a nonempty word has at most one fixed
point and word maps are injective.

In the proof of Lemma 3.1 the article counts the sets of blocks that contain a new letter.
The Lean proof bounds the same sum by weighting each word with `λ^(2n - a)`, where `a` is its
number of new letters and `λ = 4 (N + m)^ℓ`. The weighted sum factorises over the blocks and
gives the same bound `((4 (N + m)^ℓ)² 2^(-L/ℓ))^n`. Here `L = ℓ k` with `k = (4 (N + m)^ℓ)² + 2`.

The article deduces `H^t(K) = 0` from Theorem 4.3 of Angelevska, Käenmäki and Troscheit. The
library proves this consequence for systems of regular branches on the line as
`PositiveMeasure.hausdorffMeasure_eq_zero`, without the notions of weak separation and Assouad
dimension. Positive measure gives a packing bound for disjoint cylinders. Under this bound at
an exponent below one, word maps that are close in `C¹` relative to their size agree on the
attractor. Without close pairs of distinct words the partition sums grow at most linearly, so
the pressure is not positive.

## Corollary 1.3 and Remark 1.6

Both statements produce a system `f : Fin N → ℝ → ℝ` of regular branches with exponent `1`
that are smooth on `I`. Corollary 1.3 follows from Theorem 1.2 for the linear Cantor set with
two maps of ratio `λ`, `2 λ^s = 1`. The Lean corollary asserts `ContDiffOn ℝ ∞` for every
generator. The paper also describes the constructed system as non-analytic. This property
does not occur in the Lean conclusion. The paper leaves the case of analytic systems open.

`Challenge.prescribed_dimension_drop` gives `dimH K = ENNReal.ofReal s`, zero `s`-dimensional
Hausdorff measure and `IntervalPressure f t₀ 0`. Remark 1.6 states the dimension and the
pressure zero without proof and refers to the Lean development. Remark 1.5 discusses
higher-dimensional nonconformal systems. The library proves the prescribed values in
`ExtensionConstruction.exists_extension` for the linear map `x ↦ x/3 + 1/3`: finitely many
smooth copies of a small ratio `r` are adjoined in a gap that the image of the linear map does
not meet. Their number is chosen so that the derivative sum at the exponent `t₀` equals one on
the attractor, which gives pressure zero at `t₀`.

Each copy is the affine map `x ↦ r x + 1/6` plus a combination of smooth cutoffs with compact
support, each constant near disjoint clopen pieces of the attractor. The coefficients are chosen
in rounds. The lower bound for the dimension uses finite differences along one translation
coordinate and the product of restricted one-dimensional Lebesgue measures on the coordinate
intervals. A strict lower dimension bound, an open cover of small cost and a point separating a
given pair of words persist in a `C¹` neighbourhood, so a diagonal choice of the rounds gives
dimension `s`, zero `s`-dimensional measure and no exact overlaps in the limit. The slope of each
copy on the limiting attractor is recovered from the convergence of the maps and of their
derivatives.
