# Reading the proofs

The independent statements are `Challenge.dimension_drop_extension` (Theorem 1.2),
`Challenge.approximate_dimension` (Corollary 1.3) and `Challenge.prescribed_dimension_drop`
(Remark 1.6). The library versions are in `SmoothDimensionDrop.Main`.

## Theorem 1.2

The proof is `SelfConformalExtension.dimension_drop_extension`. It follows Sections 2 and 3 of
the article.

| Article | Lean declaration | What it establishes |
| --- | --- | --- |
| Pressure of a system | `PressureFunction.exists_pressure`, `PressureFunction.pressure_strictAnti`, `PressureFunction.exists_zero_between` | The limit defining the pressure exists for nonnegative exponents, is strictly decreasing, and has a zero between a positive and a negative value. |
| `P(s) = 0` and `H^s(K') > 0` under strong separation | `StrongSep.exists_partition_lt`, `StrongSep.hausdorffMeasure_ne_zero` | Above the dimension the partition sums tend to zero. The attractor has positive Hausdorff measure in its dimension. |
| Lemma 2.1 | `RepeatedWordPressure.repeated_word_pressure` | Copies of one long word map move the zero of the pressure into `(t₀, t₀ + ε)`, for all `C¹` contractions that are `C¹`-close to the word map. |
| The neighbourhood `V`, the bounds (3.1), the constant `δ₀` | `BumpStepUniform.exists_setup` | Below a threshold every admissible perturbation of the copies gives regular branches, and the extended maps are injective contractions with uniform constants. |
| One step of Section 3.1 | `Bumps.StepProperty`, proved in `BumpStepCore.step` | A bump supported in a short interval separates a given pair of words at a point of `K'` and excludes short returns to its support. The separation persists under small changes. |
| The induction and the limit, (3.2) | `Bumps.exists_limit` | Smooth limiting perturbations with supports `U_n`, without short returns, separating every pair of distinct words on `K'`. |
| Lemma 3.1, (3.3)–(3.5) | `SparseCover.hausdorffMeasure_eq_zero` | `H^q(K) = 0` for a suitable `L`, from the covering by cylinders with few new letters and images of the small supports. |
| Angelevska, Käenmäki and Troscheit, Theorem 4.3 | `PositiveMeasure.hausdorffMeasure_eq_zero` | Positive pressure at `t = dim_H K < 1` and no exact overlaps give `H^t(K) = 0`. |

The positive-measure theorem has three parts.
`PositiveMeasure.exists_packing` derives a packing bound for disjoint cylinders from positive
measure, by a density argument with the Vitali covering lemma.
`PositiveMeasure.eqOn_of_close` shows that, under this bound at an exponent below one, word maps
that are close in `C¹` relative to their size agree on the attractor. Otherwise compositions of
close pairs at tuned scales produce cylinders that fill an interval at one scale.
`PositiveMeasure.partition_le_of_no_close` bounds the partition sums linearly when distinct
words are never close, by a pigeonhole argument on dyadic size classes.

## Corollary 1.3

`ApproximateDimension.approximate_dimension` applies Theorem 1.2 to the two maps
`x ↦ λx` and `x ↦ λx + 1 - λ` with `2 λ^s = 1`, whose attractor has dimension `s`
(`ApproximateDimension.dimH_cantor_attractor`).

## Prescribed dimension and pressure zero

`PrescribedExistence.prescribed_dimension_drop` reindexes the system given by
`ExtensionConstruction.exists_extension`. That system consists of the map `x ↦ x/3 + 1/3` and
of `N + 1` smooth copies of ratio `r`, each of the form `x ↦ r x + 1/6` plus a combination of
smooth cutoffs with small coefficients. The copies map the interval into the gap `(1/12, 1/4)`,
which the original map does not meet.

| Proof step | Lean declaration | What it establishes |
| --- | --- | --- |
| Number and ratio of the copies | `ExtensionConstruction.exists_multiplicity` | For `ρ < 1`, `0 < t < T` and `η > 0` there are `N` and `0 < r < 1/12` with `ρ + (N + 1) r^T = 1`, `r^t < η` and `(N + 2) r^t > 1`. It is applied with `ρ = (1/3)^T` and `η = 1 - (1/3)^t`. |
| Pressure from the derivatives | `ExtensionConstruction.of_sum_eq` | If `∑ |f_i'|^q = λ` on the attractor, the pressure at `q` is `log λ`. This gives negative recorded pressure at `t` for the initial stage and pressure zero at `T` for the limit. |
| Initial stage | `Marker.initial`, `FiniteStage.initial_stage`, `Marker.enduring_subsystem` | All copies equal `x ↦ r x + 1/6`. An uncountable set lies in every closed set that is invariant under the original map and this copy, hence in the attractor of every later stage. |
| Choosing the supports | `FiniteStage.Stage.choose_marks` | Finitely many new smooth cutoffs leave the physical maps unchanged at the current coefficients. The recorded shift has positive pressure at a given `u < t`, and a specified input is marked. |
| Dimension from recorded pressure | `RecordedStage.Model.positive_pressure_lower_dimension` | Positive recorded pressure at `u` gives, in every small open set of coefficients, a coefficient vector whose physical attractor has Hausdorff dimension at least `u`. The proof constructs freely concatenable blocks and bounds their mean energy. |
| Separating a word pair | `PhysicalSeparation.prepare`, `PhysicalSeparation.realize_request` | After marking an input that no nonempty word fixes, an open set of coefficients in any prescribed neighbourhood distinguishes the chosen words there. |
| One finite refinement | `FinitePerturbation.refinable` | A single perturbation meets a prescribed `C^k` budget, a strict lower bound for the dimension and one word inequality, and keeps the recorded pressure at `t` negative. |
| Retaining the bounds | `RetainedRound.certify`, `NormalizedLimit.of_rounds`, `DiagonalExtension.of_refinement` | An open cover, a lower dimension bound and a word witness persist in a `C¹` neighbourhood. Summable changes produce smooth copies whose derivative on the limiting attractor is `r`, with an attractor of dimension `t`, zero `t`-dimensional measure and no exact overlaps. |

The independent challenge contains one statement hole per headline as required by its format.
The strict audit verifies every declaration in the solution and proof library.
