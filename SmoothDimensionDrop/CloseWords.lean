module

public import SmoothDimensionDrop.PositiveMeasureDefs
public import SmoothDimensionDrop.CloseWordsCount

@[expose] public section

/-! If no two distinct words of equal length have `C¹`-close maps, the partition sums at
the dimension grow at most linearly. -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- Pigeonhole. If distinct words of equal length are never `η`-close, then the partition
sums at the exponent `t = dim_H K` are bounded by a multiple of `n + 1`. -/
theorem partition_le_of_no_close (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) {η : ℝ}
    (hη : 0 < η)
    (hno : ∀ u w : List ι, u.length = w.length → u ≠ w → ¬ Close f η u w) :
    ∃ C : ℝ, ∀ n : ℕ,
      ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ C * (n + 1) := by
  classical
  obtain ⟨a, b, -, ha, hb, hb1, -, hLip, hlow, -⟩ := IntervalGeometry.generator_bounds hf
  obtain ⟨C₂, hC₂⟩ := CloseWords.card_scale_le hα hf hK ht hdim hη hno
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1)
  set C₃ := max C₂ 0 with hC₃
  refine ⟨C₃ * (m + 1), fun n => ?_⟩
  -- Every word of length `n` lies in a dyadic class `j ≤ m n`.
  have hscale : ∀ w : Fin n → ι, ∃ j ∈ Finset.range (m * n + 1),
      (1 / 2 : ℝ) ^ (j + 1) < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ (1 / 2) ^ j := by
    intro w
    have hlo : (1 / 2 : ℝ) ^ (m * n) ≤ intervalLip (wordMap f (List.ofFn w)) := by
      have h := CloseWords.pow_length_le_word_lip hf ha.le hlow (List.ofFn w)
      rw [List.length_ofFn] at h
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hm.le n).trans h
    have hup := CloseWords.word_lip_le_one hf hb hb1.le hLip (List.ofFn w)
    obtain ⟨j, hj1, hj2⟩ := CloseWords.exists_dyadic_scale ((by positivity : (0 : ℝ) < _).trans_le
      hlo) hup
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hj1, hj2⟩
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp (hlo.trans hj2)
  choose jf hjf hjb using hscale
  -- Each dyadic class contributes at most `C₃`.
  have hclass : ∀ j : ℕ, ∑ w ∈ Finset.univ.filter (fun w => jf w = j),
      intervalLip (wordMap f (List.ofFn w)) ^ t ≤ C₃ := by
    intro j
    set S := Finset.univ.filter (fun w : Fin n → ι => jf w = j)
    set r : ℝ := (1 / 2) ^ j with hr
    have hr0 : 0 < r := by positivity
    have hS : ∀ w ∈ S, r / 2 < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ r := by
      intro w hw
      have hwj : jf w = j := (Finset.mem_filter.mp hw).2
      obtain ⟨h1, h2⟩ := hjb w
      rw [hwj, pow_succ] at h1
      rw [hwj] at h2
      exact ⟨by linarith, h2⟩
    have hcard := hC₂ r hr0 (pow_le_one₀ (by norm_num) (by norm_num)) n S hS
    calc ∑ w ∈ S, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ ∑ _w ∈ S, r ^ t :=
          Finset.sum_le_sum fun w hw => Real.rpow_le_rpow
            ((half_pos hr0).trans (hS w hw).1).le (hS w hw).2 ht.le
      _ = S.card * r ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C₂ * r ^ (-t) * r ^ t := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C₂ := by
          rw [Real.rpow_neg hr0.le, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ C₃ := le_max_left _ _
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m * n + 1))
    (fun w _ => hjf w)]
  calc ∑ j ∈ Finset.range (m * n + 1), ∑ w ∈ Finset.univ.filter (fun w => jf w = j),
        intervalLip (wordMap f (List.ofFn w)) ^ t
      ≤ ∑ _j ∈ Finset.range (m * n + 1), C₃ := Finset.sum_le_sum fun j _ => hclass j
    _ = (m * n + 1 : ℕ) * C₃ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ C₃ * (m + 1) * (n + 1) := by
        have hC₃0 : 0 ≤ C₃ := le_max_right _ _
        have hmn : ((m * n + 1 : ℕ) : ℝ) ≤ (m + 1) * (n + 1) := by
          push_cast
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith

end SmoothDimensionDrop.PositiveMeasure
