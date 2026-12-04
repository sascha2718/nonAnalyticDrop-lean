# Library layout

`Challenge.lean` states the three headline results independently using Mathlib. Its statement
vocabulary is reproduced in `Solution/Definitions.lean` and `SmoothDimensionDrop/Defs.lean`.
`Solution/Transport.lean` checks the correspondence by reflexivity. `SmoothDimensionDrop/Main.lean`
states the headlines in the library namespace.
[The proof roadmap](roadmap.md) identifies the declarations corresponding to the numbered results.

Every module imports the modules it uses itself, and no module imports all of Mathlib.

## Interval systems

| Modules | Mathematical role |
| --- | --- |
| Defs | The statement vocabulary and `C¹` contractions of the interval |
| Words, Attractor | Composition rules of word maps, common prefixes, invariant sets, elementary properties of attractors |
| IntervalGeometry | Secant Lipschitz constants and derivatives within the interval, the chain rule along words, bounded distortion, small cylinders, existence of the attractor |
| Covers, Implicit | Hausdorff measure from finite covers, and the positivity criterion of Falconer's implicit theorem |
| PressureFunction | Partition sums, existence of the pressure by Fekete's lemma, strict monotonicity, zeros, criteria for its sign |
| OpenSetPressure, StrongSeparation | The open set condition, decay of partition sums above the dimension, positive Hausdorff measure in the dimension |
| Reindex | Reindexing of systems along an equivalence of the index types |

## Theorem 1.2 and Corollary 1.3

| Modules | Mathematical role |
| --- | --- |
| RepeatedWordPressure | Lemma 2.1 |
| Bump, BumpDefs, BumpStepWords, BumpStepUniform, BumpStepCore, BumpLimit | Section 3.1: admissible perturbations, the threshold below which they give regular branches, one separating bump with its stability, the induction over all pairs of words and the smooth limit |
| Gaps, SparseCoverWords, SparseCoverCount, SparseCoverSum, SparseCoverSets, SparseCover | Lemma 3.1 |
| PositiveMeasureDefs, MeasurePackingBasic, MeasurePackingDensity, MeasurePackingRegular, MeasurePacking | Positive Hausdorff measure in the dimension gives a packing bound for disjoint cylinders |
| NearIdentityChainsReal, NearIdentityChainsWords, NearIdentityChainsImage, NearIdentityChainsStep, NearIdentityChainsPacking, NearIdentityChains | Under the packing bound below dimension one, word maps that are close in `C¹` relative to their size agree on the attractor |
| CloseWordsCodes, CloseWordsCount, CloseWords | Without close pairs of distinct words the partition sums grow at most linearly |
| PositiveMeasure | Positive measure in the dimension and no exact overlaps exclude a dimension drop on the line |
| SelfConformalExtension | Assembly of Theorem 1.2 |
| ApproximateDimension | The linear Cantor set of dimension `s` and Corollary 1.3 |
| Main | The three headline statements |

## Prescribed dimension and pressure zero

`ExtensionConstruction` adjoins smooth maps to the one-map linear system `x ↦ x/3 + 1/3` so that
the attractor has a prescribed dimension `t` and the pressure vanishes at a prescribed `T > t`.
`PrescribedExistence` reindexes the result.

| Modules | Mathematical role |
| --- | --- |
| TranslationEnergy, BlockGeometry, BlockSeparation, SynchronizedBlocks | Codes of infinite words, their dependence on one translation coordinate, transversality between the original map and the copies, finite energy and the lower bound for the dimension |
| RecordedPressure, RecordedDynamics, RecordedStage, RecordedMarking | Finite stages with their physical and recorded addresses, recorded pressure, the stationary measure without atoms, return times, cutoffs and the selection of finitely many clopen pieces |
| RecordedBlockSelection, RecordedDimension, StageDimension | Freely concatenable blocks of a recording with positive pressure, and the dimension of the physical attractor for almost every coefficient vector |
| ParameterBox, StageStability, WordSeparation, PhysicalSeparation, NegativePressure | Small coefficient boxes, stability of the recording under changes of the coefficients, separation of a chosen pair of words on an open set of coefficients, persistence of negative recorded pressure |
| DimensionStability, RecordedCovers, RetainedRound | `C¹` neighbourhoods of a system: persistence of open covers, of lower dimension bounds and of separating inputs |
| Marker, IndexedCopies, FiniteStage, StageMarking, FinitePerturbation | The fixed copy in the gap, the initial stage, the labels of the extended system, and one refinement round |
| Cutoffs, RoundInduction, SmoothRounds, PerturbationLimit, NormalizedLimit, DiagonalExtension | Nested perturbation budgets, smooth convergence of the rounds, the derivative on the limiting attractor and the diagonal argument |
| ExtensionConstruction, PrescribedExistence | The number and ratio of the copies, pressure from a constant derivative sum, assembly of the extension and of the existence statement |

The letters of a finite stage are the original map, one fixed copy in the gap, and the moving
copies. The recorded alphabet also records the plateau on which a moving copy acts.
