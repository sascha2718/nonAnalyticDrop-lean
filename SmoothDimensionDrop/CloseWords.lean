module

public import SmoothDimensionDrop.CloseWordsCount

@[expose] public section

/-! If no two distinct words have `C¹`-close maps, the partition sums at the dimension grow at
most linearly. -/

namespace SmoothDimensionDrop.PositiveMeasure

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- Pigeonhole. If distinct words are never `η`-close, then the partition sums at the exponent
`t = dim_H K` are bounded by a multiple of `n + 1`. -/
theorem partition_le_of_no_close (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) {η : ℝ}
    (hη : 0 < η)
    (hno : ∀ u w : List ι, u ≠ w → ¬ Close f η u w) :
    ∃ C : ℝ, ∀ n : ℕ,
      ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ C * (n + 1) := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := IntervalGeometry.exists_word_bounds fun i => (hf i).c1Branch
  have ha1 := hab.trans_lt hb1
  obtain ⟨C, hC⟩ := CloseWords.sum_scale_le hα hf hK ht hdim hη hno ha
  refine ⟨C, fun n => ?_⟩
  -- Every word of length `n` lies in a class `a ^ (j + 1) < ‖w‖ ≤ a ^ j` with `j ≤ n`.
  have hscale : ∀ w : Fin n → ι, ∃ j ∈ Finset.range (n + 1),
      a ^ (j + 1) < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ a ^ j := by
    intro w
    have hlo : a ^ n ≤ intervalLip (wordMap f (List.ofFn w)) := by simpa using (hw (List.ofFn w)).1
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one ((pow_pos ha n).trans_le hlo)
      ((hw _).2.trans (pow_le_one₀ (ha.trans_le hab).le hb1.le)) ha ha1
    exact ⟨j, Finset.mem_range_succ_iff.mpr
      ((pow_le_pow_iff_right_of_lt_one₀ ha ha1).mp (hlo.trans hj2)), hj1, hj2⟩
  choose jf hjf hjb using hscale
  rw [← Finset.sum_fiberwise_of_maps_to (fun w _ => hjf w)]
  calc _ ≤ ∑ _j ∈ Finset.range (n + 1), C := Finset.sum_le_sum fun j _ =>
        hC (a ^ j) (pow_pos ha j) (pow_le_one₀ ha.le ha1.le) n _ fun w hw => by
          rw [← (Finset.mem_filter.mp hw).2, ← pow_succ']
          exact hjb w
    _ = C * (n + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end SmoothDimensionDrop.PositiveMeasure
