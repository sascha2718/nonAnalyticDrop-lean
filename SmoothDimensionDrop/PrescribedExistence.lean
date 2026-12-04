module

public import SmoothDimensionDrop.ExtensionConstruction
public import SmoothDimensionDrop.Reindex

@[expose] public section

/-! Existence of smooth self-conformal systems with prescribed Hausdorff dimension and
pressure zero, from the extension of the linear system `x ↦ x/3 + 1/3`. -/

namespace SmoothDimensionDrop.PrescribedExistence

open MeasureTheory
open scoped ContDiff

/-- For every `0 < s < 1` and `t₀ > s` there is a finite system of smooth contractions of
`I` with nonvanishing derivatives and no exact overlaps whose attractor has Hausdorff
dimension `s`, zero `s`-dimensional Hausdorff measure, and pressure zero `t₀`. -/
theorem prescribed_dimension_drop (s t₀ : ℝ) (hs : 0 < s) (hs₁ : s < 1) (ht₀ : s < t₀) :
    ∃ (N : ℕ) (f : Fin N → ℝ → ℝ) (K : Set ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal s ∧ Measure.hausdorffMeasure s K = 0 ∧
      IntervalPressure f t₀ 0 := by
  obtain ⟨M,F,K,hreg,hF,hK,hno,hdim,hμ,hP⟩ := ExtensionConstruction.exists_extension hs ht₀ hs₁
  let e := (Fintype.equivFin (BlockGeometry.Letter (Fin M))).symm
  exact ⟨_,F ∘ e,K,fun i => hreg (e i),fun i => hF (e i),
    Reindex.isAttractor_comp_equiv F e hK,mt (Reindex.hasExactOverlap_of_comp_equiv F e) hno,
    hdim,hμ,Reindex.intervalPressure_comp_equiv F e hP⟩

end SmoothDimensionDrop.PrescribedExistence
