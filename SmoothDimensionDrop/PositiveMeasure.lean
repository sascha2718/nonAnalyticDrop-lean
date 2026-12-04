module

public import SmoothDimensionDrop.CloseWords
public import SmoothDimensionDrop.MeasurePacking
public import SmoothDimensionDrop.NearIdentityChains
public import SmoothDimensionDrop.PressureFunction

@[expose] public section

/-! A self-conformal attractor on the line with positive Hausdorff measure in its dimension
`t < 1` and no exact overlaps has nonpositive pressure at `t`
(Angelevska, Käenmäki and Troscheit, Theorem 4.3). -/

namespace SmoothDimensionDrop.PositiveMeasure

open MeasureTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- A dimension drop without exact overlaps forces zero Hausdorff measure in the
dimension. Positive measure gives the packing bound, under which close word maps agree on `K`;
without exact overlaps the partition sums then grow at most linearly. -/
theorem hausdorffMeasure_eq_zero (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t p : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hdim : dimH K = ENNReal.ofReal t) (hno : ¬ HasExactOverlap f K)
    (hp : IntervalPressure f t p) (hp0 : 0 < p) : Measure.hausdorffMeasure t K = 0 := by
  by_contra hpos
  obtain ⟨C, hpack⟩ := exists_packing hα hf hK ht hdim hpos
  obtain ⟨η, hη, hclose⟩ := eqOn_of_close hα hf hK ht ht1 hpack
  obtain ⟨C', hC'⟩ := partition_le_of_no_close hα hf hK ht hdim hη
    (fun u w huw h => hno ⟨u, w, huw, hclose u w h⟩)
  exact (PressureFunction.nonpos_of_partition_le_linear (fun i => (hf i).c1Branch) hp hC').not_gt
    hp0

end SmoothDimensionDrop.PositiveMeasure
