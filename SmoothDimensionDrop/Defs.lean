module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace SmoothDimensionDrop

open Filter Topology
open scoped ENNReal NNReal ContDiff

-- BEGIN STATEMENT VOCABULARY

/-- The interval `I = [0,1]`. -/
abbrev I : Set ℝ := Set.Icc 0 1

/-- The map `f_w = f_{i_1} ∘ ⋯ ∘ f_{i_n}` of a finite word `w = i_1 ⋯ i_n`. The first
letter is the outermost map and the empty word acts as the identity. -/
def wordMap {ι : Type*} (f : ι → ℝ → ℝ) (w : List ι) : ℝ → ℝ :=
  w.foldr (fun i g => f i ∘ g) id

/-- `K` is an attractor of the system: a nonempty compact subset of `I` with
`K = ⋃ i, f_i(K)`. -/
def IsAttractor {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ K ⊆ I ∧ K = ⋃ i, f i '' K

/-- An exact overlap: two distinct finite words, of arbitrary lengths, whose maps agree
on `K`. -/
def HasExactOverlap {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ u v : List ι, u ≠ v ∧ Set.EqOn (wordMap f u) (wordMap f v) K

/-- The Lipschitz constant on the closed interval, computed from secant slopes. -/
noncomputable def intervalLip (f : ℝ → ℝ) : ℝ :=
  sSup {q | ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ q = |f x - f y| / |x - y|}

/-- Geometric pressure from the Lipschitz constants of the interval word maps. -/
def IntervalPressure {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (t p : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
    Real.log (∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t) / n)
    atTop (𝓝 p)

/-- A contracting interval generator of class C^(1+α) with nonvanishing derivative. -/
def RegularBranch (α : ℝ) (f : ℝ → ℝ) : Prop :=
  Set.MapsTo f I I ∧ ContDiffOn ℝ 1 f I ∧
  (∀ x ∈ I, derivWithin f I x ≠ 0) ∧ intervalLip f < 1 ∧
  ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ I, ∀ y ∈ I,
    |derivWithin f I x - derivWithin f I y| ≤ H * |x - y| ^ α

/-- The strong separation condition: the first-level images of `K` are pairwise disjoint. -/
def StrongSeparation {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) : Prop :=
  Pairwise (fun i j => Disjoint (f i '' K) (f j '' K))

-- END STATEMENT VOCABULARY

/-- A `C¹` contraction of `I`. -/
def C1Contraction (f : ℝ → ℝ) : Prop :=
  Set.MapsTo f I I ∧ ContDiffOn ℝ 1 f I ∧ intervalLip f < 1

/-! The open set condition and box dimensions. -/

/-- The open set condition for interval generators. -/
def OpenSetCondition {ι : Type*} (f : ι → ℝ → ℝ) : Prop :=
  ∃ O : Set ℝ, IsOpen O ∧ O.Nonempty ∧ O ⊆ Set.Ioo 0 1 ∧
    (∀ i, Set.MapsTo (f i) O O) ∧ Pairwise (fun i j => Disjoint (f i '' O) (f j '' O))

/-- `N_r(E) ≤ r^{-s}` for all sufficiently small `r`, where `N_r(E)` is the least number
of closed balls of radius `r` that cover `E`. -/
def UpperBoxDimLE (E : Set ℝ) (s : ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    (Metric.externalCoveringNumber r.toNNReal E : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s))

/-- `N_r(E) ≤ r^{-s}` for arbitrarily small `r`. -/
def LowerBoxDimLE (E : Set ℝ) (s : ℝ) : Prop :=
  ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    (Metric.externalCoveringNumber r.toNNReal E : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s))

/-- The upper box dimension. -/
noncomputable def upperBoxDim (E : Set ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : UpperBoxDimLE E (s : ℝ)), (s : ℝ≥0∞)

/-- The lower box dimension. The box dimension exists when it equals `upperBoxDim`. -/
noncomputable def lowerBoxDim (E : Set ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : LowerBoxDimLE E (s : ℝ)), (s : ℝ≥0∞)

end SmoothDimensionDrop
