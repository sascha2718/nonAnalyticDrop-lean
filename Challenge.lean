module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace Challenge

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

/-- Theorem 1.2. Let `f` be a finite system of `C^(1+α)` contractions of `I` with
nonvanishing derivatives that satisfies the strong separation condition, with attractor
`K'` of Hausdorff dimension `s ∈ (0,1)`. For every `t₀ > s` and `ε > 0` there are finitely
many further maps `g` such that the extended system has an attractor `K ⊇ K'` and no exact
overlaps on `K`, the Hausdorff dimension `t` of `K` satisfies `s < t < min {s + ε, 1, t₀}`
and `H^t(K) = 0`, the pressure vanishes at some `p ∈ (t₀, t₀ + ε)`, and every new map is
`f_v + b` on `I` for one nonempty word `v` and a smooth function `b` of `C¹` size at most
`ε`. -/
theorem dimension_drop_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) (f : ι → ℝ → ℝ)
    (hf : ∀ i, RegularBranch α (f i)) (K' : Set ℝ) (hK' : IsAttractor f K')
    (hsep : StrongSeparation f K') (s t₀ ε : ℝ) (hs : 0 < s) (hs₁ : s < 1)
    (hdim : dimH K' = ENNReal.ofReal s) (ht₀ : s < t₀) (hε : 0 < ε) :
    ∃ (M : ℕ) (g : Fin M → ℝ → ℝ) (v : List ι) (K : Set ℝ) (t p : ℝ),
      (∀ j, RegularBranch α (g j)) ∧ IsAttractor (Sum.elim f g) K ∧
      K' ⊆ K ∧ ¬ HasExactOverlap (Sum.elim f g) K ∧
      dimH K = ENNReal.ofReal t ∧ s < t ∧ t < min (s + ε) (min 1 t₀) ∧
      MeasureTheory.Measure.hausdorffMeasure t K = 0 ∧
      t₀ < p ∧ p < t₀ + ε ∧ IntervalPressure (Sum.elim f g) p 0 ∧
      v ≠ [] ∧ ∀ j, ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, |b x| ≤ ε ∧ |deriv b x| ≤ ε) ∧
        ∀ x ∈ I, g j x = wordMap f v x + b x := by
  sorry

/-- Corollary 1.3. For `0 < s < 1`, `t₀ > s` and `ε > 0` there is a finite system of smooth
contractions of `I` with nonvanishing derivatives and no exact overlaps whose attractor has
Hausdorff dimension in `(s, s + ε)` and whose pressure vanishes at a point of
`(t₀, t₀ + ε)`. -/
theorem approximate_dimension (s t₀ ε : ℝ) (hs : 0 < s) (hs₁ : s < 1) (ht₀ : s < t₀)
    (hε : 0 < ε) :
    ∃ (N : ℕ) (f : Fin N → ℝ → ℝ) (K : Set ℝ) (t p : ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal t ∧ s < t ∧ t < s + ε ∧
      t₀ < p ∧ p < t₀ + ε ∧ IntervalPressure f p 0 := by
  sorry

/-- Prescribed dimension drop. For every `0 < s < 1` and `t₀ > s` there is a finite system
of smooth contractions of `I` with nonvanishing derivatives and no exact overlaps whose
attractor has Hausdorff dimension `s`, zero `s`-dimensional Hausdorff measure, and
pressure zero `t₀`. -/
theorem prescribed_dimension_drop (s t₀ : ℝ) (hs : 0 < s) (hs₁ : s < 1) (ht₀ : s < t₀) :
    ∃ (N : ℕ) (f : Fin N → ℝ → ℝ) (K : Set ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal s ∧ MeasureTheory.Measure.hausdorffMeasure s K = 0 ∧
      IntervalPressure f t₀ 0 := by
  sorry

end Challenge
