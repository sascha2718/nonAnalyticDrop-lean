# Library layout

`Challenge.lean` states the three headline results independently using Mathlib. Its statement
vocabulary is reproduced in `Solution/Definitions.lean` and `SmoothDimensionDrop/Defs.lean`.
`Solution/Transport.lean` checks the correspondence by reflexivity. `SmoothDimensionDrop/Main.lean`
states the headlines in the library namespace.
[The proof roadmap](roadmap.md) identifies the declarations corresponding to the numbered results.

## Theorem 1.2 and Corollary 1.3

| Modules | Mathematical role |
| --- | --- |
| IntervalGeometry, ConformalPressure | Interval derivatives for either orientation, the chain rule along words, bounded distortion, small cylinders, box dimension |
| PressureFunction | Partition sums, existence of the pressure by Fekete's lemma, strict monotonicity, zeros, criteria for its sign |
| RepeatedWordPressure | Lemma 2.1 |
| StrongSeparation | The open set condition, decay of partition sums above the dimension, positive Hausdorff measure in the dimension |
| BumpDefs, BumpStep and its helpers, BumpLimit | Section 3.1: admissible perturbations, one separating bump with its stability, the induction over all pairs of words and the smooth limit |
| SparseCover and its helpers | Lemma 3.1 |
| PositiveMeasureDefs, MeasurePacking and its helpers, CloseWords and its helpers, NearIdentityChains and its helpers, PositiveMeasure | Positive Hausdorff measure in the dimension and no exact overlaps exclude a dimension drop on the line |
| SelfConformalExtension | Assembly of Theorem 1.2 |
| Reindex, ApproximateDimension | Reindexing of systems, the linear Cantor set of dimension s, Corollary 1.3 |

## Prescribed dimension and pressure zero

`PrescribedDimensions` extends every system with the open set condition to a system whose
attractor has a prescribed dimension `t` and whose pressure vanishes at a prescribed `t₀`.
`PrescribedExistence` applies it to a one-map linear system.

| Modules | Mathematical role |
| --- | --- |
| OpenSetPressure | OSC packing, the transfer formula and the strict eigenvalue bound |
| Normalization, CoordinateTransport, Marker, Pullback, OriginalExtension | Eigenfunctions, the normalising chart, the unchanged affine branch and the inverse coordinate change |
| RecordedStage, RecordedPressure, RecordedDynamics, RecordedMarking, StageMarking | Physical and recorded addresses, the stationary measure, return times, cutoffs, word counts and selection of a finite family of clopen pieces |
| RecordedBlockSelection, SynchronizedBlocks, BlockGeometry, BlockSeparation, TranslationEnergy, RecordedDimension, FiniteBlockDimension, StageDimension | The synchronised subsystem, parameter transversality, finite energy and the dimension of the physical attractor |
| ParameterBox, StageStability, NegativePressure, PhysicalSeparation, WordSeparation | Small coefficient boxes, stability of the recording rule and inequalities at an input of the fixed subsystem |
| FiniteStage, FinitePerturbation, RecordedCovers, RetainedRound, DimensionStability | Finite physical stages, cylinder covers and lower dimension bounds on an open neighbourhood of the perturbed maps |
| Cutoffs, RoundInduction, SmoothRounds, PerturbationLimit, NormalizedLimit, DiagonalExtension | Nested perturbation budgets, smooth convergence, identification of the limiting derivative and the diagonal argument |
| ExtensionConstruction, PrescribedDimensions, PrescribedExistence | Assembly of the extension theorem and of the existence statement |

The finite-stage alphabet distinguishes an original label, one fixed copy, and the moving
copies. The recorded alphabet also includes the plateau on which a moving copy acts.
`IndexedCopies` identifies the physical labels with the two disjoint alphabets of the extension.

`Implicit` proves the implicit-mapping criterion underlying the dimension estimates.
`ThreeMapExample` proves an explicit three-map instance of the construction of Section 3 with
numerical bounds.
