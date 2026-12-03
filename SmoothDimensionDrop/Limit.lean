module

public import SmoothDimensionDrop.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-! Passage to the limiting cover, dimension bounds and word inequalities. -/

namespace SmoothDimensionDrop.Limit

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- Finite covers of vanishing mesh and cost in the limit system imply zero
Hausdorff measure at the target exponent. -/
theorem measure_zero_of_covers {K : Set ℝ} {t : ℝ} {m : ℕ → ℕ}
    (U : ∀ n, Fin (m n) → Set ℝ) {mesh cost : ℕ → ℝ≥0∞}
    (hm : Tendsto mesh atTop (𝓝 0)) (hc : Tendsto cost atTop (𝓝 0))
    (hdiam : ∀ n i, Metric.ediam (U n i) ≤ mesh n) (hcov : ∀ n, K ⊆ ⋃ i, U n i)
    (hsum : ∀ n, ∑ i, Metric.ediam (U n i) ^ t ≤ cost n) :
    Measure.hausdorffMeasure t K = 0 := by
  apply le_antisymm _ zero_le
  calc Measure.hausdorffMeasure t K
      ≤ liminf (fun n => ∑ i, Metric.ediam (U n i) ^ t) atTop :=
        Measure.hausdorffMeasure_le_liminf_sum t K mesh hm U
          (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
    _ ≤ liminf cost atTop := Filter.liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := hc.liminf_eq

theorem dimension_of_lower_bounds {K : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hμ : Measure.hausdorffMeasure t K = 0) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 t))
    (hlo : ∀ j, ENNReal.ofReal (v j) ≤ dimH K) : dimH K = ENNReal.ofReal t := by
  apply le_antisymm _ (le_of_tendsto (ENNReal.tendsto_ofReal hv) (Eventually.of_forall hlo))
  let d : ℝ≥0 := ⟨t, ht⟩
  have h : dimH K ≤ (d : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top
    (show Measure.hausdorffMeasure (d : ℝ) K ≠ ⊤ by change Measure.hausdorffMeasure t K ≠ ⊤; rw [hμ]; exact ENNReal.zero_ne_top)
  change dimH K ≤ (t.toNNReal : ℝ≥0∞)
  rwa [show t.toNNReal = d from NNReal.eq (Real.coe_toNNReal _ ht)]

/-- Each word pair retains a witness in the fixed subsystem. -/
theorem no_overlap_of_witnesses {ι : Type*} {f : ι → ℝ → ℝ} {K S : Set ℝ}
    (hS : S ⊆ K) (hw : ∀ u v : List ι, u ≠ v → ∃ x ∈ S, wordMap f u x ≠ wordMap f v x) :
    ¬ HasExactOverlap f K := by
  rintro ⟨u, v, huv, h⟩
  obtain ⟨x, hx, hne⟩ := hw u v huv
  exact hne (h (hS hx))

end SmoothDimensionDrop.Limit
