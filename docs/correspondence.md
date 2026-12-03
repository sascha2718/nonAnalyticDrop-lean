# Statement correspondence

The article has four numbered results and one unnumbered statement with Lean counterparts.
The correspondence checker verifies the list of numbered results, the source fingerprint and
that the library states each headline with the type given in `Challenge.lean`.

| Article | Lean |
| --- | --- |
| Theorem 1.2 (`thm:main`) | `Challenge.dimension_drop_extension` |
| Corollary 1.3 (`cor:approximate-dimension`) | `Challenge.approximate_dimension` |
| Lemma 2.1 (`thm:repeated-word-pressure`) | `SmoothDimensionDrop.RepeatedWordPressure.repeated_word_pressure` |
| Lemma 3.1 (`thm:dimension-upper-bound`) | `SmoothDimensionDrop.SparseCover.hausdorffMeasure_eq_zero` |
| Introduction: attractor of dimension `s` with pressure zero `t₀`, for `s ∈ (0,1)` and `t₀ > s` | `Challenge.prescribed_dimension_drop` |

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
which are the suprema of the derivatives. The zero of the pressure is unique by
`PressureFunction.pressure_strictAnti`.

## Lemmas 2.1 and 3.1

Lemma 2.1 is stated for copies `g_1, …, g_m` that are regular branches with
`|g_j - f_v| ≤ δ` and `|g_j' - f_v'| ≤ δ` on `I`. The hypothesis `P(t₀) < 0` is
`IntervalPressure f t₀ p₀` with `p₀ < 0`.

The sets `U_n` of Section 3 are indexed from zero in Lean. The bounds `diam U_n ≤ exp (-n²)` and
the excluded returns `1 ≤ |h| < 2^n L` read `exp (-(n+1)²)` and `2^(n+1) * L` for `U n`.

Lemma 3.1 fixes `L` before the construction. Its Lean statement takes a partition sum of the
original system below `1/4` at the exponent `q`, which exists for `q > s` by
`StrongSep.exists_partition_lt`, and yields `L ≥ 2` such that `H^q(K) = 0` for every system
extended by regular branches that coincide with `f_v` outside sets `U n` with the diameter bound
and without the excluded returns.

## Proof details

The article enumerates the pairs of words by length, so that the two words of a pair that agree
on `K'` begin with different letters. In `Bumps.StepProperty` the common prefix of the two words
is removed by injectivity, and `Bumps.exists_limit` uses an arbitrary enumeration of the pairs.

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

## Corollary 1.3 and the prescribed dimensions

Both statements produce a system `f : Fin N → ℝ → ℝ` of regular branches with exponent `1`
that are smooth on `I`. Corollary 1.3 follows from Theorem 1.2 for the linear Cantor set with
two maps of ratio `λ`, `2 λ^s = 1`.

`Challenge.prescribed_dimension_drop` gives `dimH K = ENNReal.ofReal s`, zero `s`-dimensional
Hausdorff measure and `IntervalPressure f t₀ 0`. It follows from
`SmoothDimensionDrop.prescribed_dimensions`: for a system of regular branches with the open set
condition and attractor `K₀`, and for `dim_H K₀ < t < 1` and `t < t₀`, there is an extension
whose attractor has Hausdorff and box dimension `t`, zero `t`-dimensional Hausdorff measure,
pressure zero `t₀` and no exact overlaps. The new maps approximate one original word map in
the Hölder norm and are smooth when the original maps are similarities.

In that proof the positive transfer eigenfunction is a cluster point of normalised Cesàro
averages in a compact product. The OSC pressure bound comes from a packing argument, and a
strict lower dimension bound persists by separated cylinders. Each cutoff is smooth, has
compact support, and is constant on neighbourhoods of disjoint clopen pieces of the physical
attractor. The parameter estimate uses finite differences along one translation coordinate and
the product of restricted one-dimensional Lebesgue measures on the coordinate intervals. In the
limiting system the slope of each copy is recovered from convergence of the maps and
derivatives, convergence of the finite-stage attractors, and a common Hölder bound.
