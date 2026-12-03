# Reading the proofs

The independent statements are `Challenge.dimension_drop_extension` (Theorem 1.2),
`Challenge.approximate_dimension` (Corollary 1.3) and `Challenge.prescribed_dimension_drop`
(the prescribed dimensions of the Introduction). The library versions are in
`SmoothDimensionDrop.Main`.

## Theorem 1.2

The proof is `SelfConformalExtension.dimension_drop_extension`. It follows Sections 2 and 3 of
the article.

| Article | Lean declaration | What it establishes |
| --- | --- | --- |
| Pressure of a system | `PressureFunction.exists_pressure`, `pressure_strictAnti`, `exists_zero_between` | The limit defining the pressure exists for nonnegative exponents, is strictly decreasing, and has a zero between a positive and a negative value. |
| `P(s) = 0` and `H^s(K') > 0` under strong separation | `StrongSep.exists_partition_lt`, `StrongSep.hausdorffMeasure_ne_zero` | Above the dimension the partition sums tend to zero. The attractor has positive Hausdorff measure in its dimension. |
| Lemma 2.1 | `RepeatedWordPressure.repeated_word_pressure` | Copies of one long word map move the zero of the pressure into `(t₀, t₀ + ε)`, stably in `C¹`. |
| The neighbourhood `V`, the bounds (3.1), the constant `δ₀` | `Bumps.exists_threshold` | Below a threshold every admissible perturbation of the copies gives regular branches. |
| One step of Section 3.1 | `Bumps.StepProperty`, `Bumps.StabProperty`, proved in `Bumps.exists_threshold` | A bump supported in a short interval separates a given pair of words at a point of `K'` and excludes short returns to its support. Both properties persist under small changes. |
| The induction and the limit, (3.2) | `Bumps.exists_limit` | Smooth limiting perturbations with supports `U_n`, without short returns, separating every pair of distinct words on `K'`. |
| Lemma 3.1, (3.3) | `SparseCover.hausdorffMeasure_eq_zero` | `H^q(K) = 0` for a suitable `L`, from the covering by cylinders with few new letters. |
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

`PrescribedExistence.prescribed_dimension_drop` applies `prescribed_dimensions` to the single map
`x ↦ x/3 + 1/3`. The proof of `prescribed_dimensions` starts in `PrescribedDimensions`.

| Proof step | Lean declaration | What it establishes |
| --- | --- | --- |
| Pressure normalisation | `CoordinateTransport.original_chart`, `OpenSetPressure.eigenvalue_lt_one`, `Marker.choose_parameters` | A positive transfer eigenfunction gives the chart. The OSC gives the strict eigenvalue bound. A gap near the old attractor accommodates the required number of copies. |
| Choosing the supports | `RecordedStage.Model.choose_supports` | Finitely many new smooth cutoffs leave the physical maps unchanged at the current coefficients. Their recorded shift has negative pressure at t and positive pressure at u. A specified input can be marked in the first piece. |
| Dimension from recorded pressure | `RecordedStage.Model.positive_pressure_lower_dimension` | In sufficiently small boxes almost every coefficient vector gives Hausdorff dimension at least u for the physical attractor. The proof constructs freely concatenable blocks and bounds their mean energy. |
| Separating a word pair | `PhysicalSeparation.prepare`, `PhysicalSeparation.realize_request` | After marking a nonperiodic input in the fixed subsystem, a nonempty open set of coefficients distinguishes the chosen words there. |
| One finite refinement | `FinitePerturbation.Geometry.refinable` | A positive-volume box inside the open set separating the chosen pair yields a single perturbation with the dimension bound, negative recorded pressure and the prescribed smoothness budget. |
| Retaining the bounds | `RetainedRound.certify`, `NormalizedLimit.of_rounds`, `DiagonalExtension.of_refinement` | An open cover, a lower dimension bound and a word witness persist. Summable changes produce smooth copies with the prescribed derivative on the limiting attractor. |
| Return to the original coordinates | `OriginalExtension.prescribed_of_normalized` | Bi-Lipschitz conjugacy, transfer weights and the common-word estimate give the original-coordinate conclusions. |

The independent challenge contains one statement hole per headline as required by its format.
The strict audit verifies every declaration in the solution and proof library.
