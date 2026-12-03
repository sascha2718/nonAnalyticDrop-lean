module

public import SmoothDimensionDrop.MeasurePacking
public import SmoothDimensionDrop.CloseWords
public import SmoothDimensionDrop.NearIdentityChains
public import SmoothDimensionDrop.PressureFunction

@[expose] public section

/-! A self-conformal attractor on the line with positive Hausdorff measure in its dimension
`t < 1` and no exact overlaps has nonpositive pressure at `t`
(Angelevska, Käenmäki and Troscheit, Theorem 4.3). -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- Positive measure and no exact overlaps bound the partition sums linearly. -/
theorem partition_le_of_positive_measure (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hdim : dimH K = ENNReal.ofReal t) (hpos : Measure.hausdorffMeasure t K ≠ 0)
    (hno : ¬ HasExactOverlap f K) :
    ∃ C : ℝ, ∀ n : ℕ,
      ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ C * (n + 1) := by
  obtain ⟨C, hC, hpack⟩ := exists_packing hα hf hK ht hdim hpos
  obtain ⟨η, hη, hclose⟩ := eqOn_of_close hα hf hK ht ht1 hC hpack
  exact partition_le_of_no_close hα hf hK ht hdim hη
    (fun u w _ huw h => hno ⟨u, w, huw, hclose u w h⟩)

/-- A dimension drop without exact overlaps forces zero Hausdorff measure in the
dimension. -/
theorem hausdorffMeasure_eq_zero (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t p : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hdim : dimH K = ENNReal.ofReal t) (hno : ¬ HasExactOverlap f K)
    (hp : IntervalPressure f t p) (hp0 : 0 < p) : Measure.hausdorffMeasure t K = 0 := by
  by_contra hpos
  obtain ⟨C, hC⟩ := partition_le_of_positive_measure hα hf hK ht ht1 hdim hpos hno
  exact absurd (PressureFunction.nonpos_of_partition_le_linear hp hC) (not_le.mpr hp0)

end SmoothDimensionDrop.PositiveMeasure
