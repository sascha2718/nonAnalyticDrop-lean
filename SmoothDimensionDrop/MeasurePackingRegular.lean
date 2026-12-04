module

public import SmoothDimensionDrop.MeasurePackingBasic
public import SmoothDimensionDrop.MeasurePackingDensity
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-! Upper Ahlfors regularity of the Hausdorff measure of an attractor with positive measure
in its dimension `t`: `μH[t] (K ∩ B(x, R)) ≤ M R ^ t` for all balls. A ball violating the
bound is copied by the word maps to arbitrarily small balls of too large density about the
points of a set of positive measure, which contradicts the upper density bound. -/

namespace SmoothDimensionDrop.MeasurePackingRegular

open Set MeasureTheory Metric IntervalGeometry

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The points lying in images `f_w '' E` for words `w` of arbitrarily large length form a
set of positive measure when `μH[t] E > 0`. For each length `n`, a Vitali subfamily of the
balls `B(f_w 0, ‖f_w‖)` gives disjoint images whose enlarged balls cover `K`, so the images
of `E` under the words of length `n` have total measure at least a constant times `μH[t] E`. -/
theorem measure_limsup_ne_zero (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : μH[t] K ≠ 0) {E : Set ℝ} (hEc : IsCompact E) (hEK : E ⊆ K) (hE : μH[t] E ≠ 0) :
    μH[t] (⋂ n : ℕ, ⋃ (w : List ι) (_ : n ≤ w.length), wordMap f w '' E) ≠ 0 := by
  obtain ⟨c, hc, himg⟩ := MeasurePackingBasic.exists_le_hausdorffMeasure_image hα hf ht.le
  obtain ⟨c₀, hc₀, hcont⟩ := MeasurePackingBasic.exists_content (κ := List ι) ht hpos
  have hfB := fun i => (hf i).c1Branch
  have hL0 := intervalLip_pos hfB
  have hEI : E ⊆ I := hEK.trans hK.subset_I
  set H : ℕ → Set ℝ := fun n => ⋃ (w : List ι) (_ : n ≤ w.length), wordMap f w '' E
  have hball : ∀ w : List ι, ∀ y ∈ I,
      wordMap f w y ∈ closedBall (wordMap f w 0) (intervalLip (wordMap f w)) := fun w y hy => by
    have h := lip_bound (word_contDiffOn hf w) hy ⟨le_rfl, zero_le_one⟩
    rw [sub_zero, abs_of_nonneg hy.1] at h
    exact h.trans (mul_le_of_le_one_right (hL0 w).le hy.2)
  have hmeas : ∀ w : List ι, MeasurableSet (wordMap f w '' E) := fun w =>
    (hEc.image_of_continuousOn ((word_contDiffOn hf w).continuousOn.mono
      hEI)).isClosed.measurableSet
  have hlevel : ∀ n : ℕ, ENNReal.ofReal (c * (c₀ / 10 ^ t)) * μH[t] E ≤ μH[t] (H n) := by
    intro n
    obtain ⟨u, hu, hdisj, hcov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall {w : List ι | w.length = n}
        (fun w => wordMap f w 0) (fun w => intervalLip (wordMap f w)) 1
        (fun w _ => intervalLip_le_one hfB w) 5 (by norm_num)
    have hufin : u.Finite := (List.finite_length_eq ι n).subset hu
    have hcont' := hcont hufin.toFinset (fun v => wordMap f v 0)
      (fun v => 5 * intervalLip (wordMap f v)) (fun v _ => by have := hL0 v; positivity)
      fun x hx => by
        obtain ⟨w, hw, y, hy, rfl⟩ := hK.exists_word n hx
        obtain ⟨v, hv, hsub⟩ := hcov w hw
        exact mem_iUnion₂.mpr ⟨v, hufin.mem_toFinset.mpr hv, hsub (hball w y (hK.subset_I hy))⟩
    have hsum : c * (c₀ / 10 ^ t) ≤ ∑ v ∈ hufin.toFinset, c * intervalLip (wordMap f v) ^ t := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [div_le_iff₀' (by positivity), Finset.mul_sum]
      refine hcont'.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
      rw [← Real.mul_rpow (by norm_num) (hL0 v).le]
      ring_nf
    calc ENNReal.ofReal (c * (c₀ / 10 ^ t)) * μH[t] E
        ≤ ENNReal.ofReal (∑ v ∈ hufin.toFinset, c * intervalLip (wordMap f v) ^ t) * μH[t] E := by
          gcongr
      _ = ∑ v ∈ hufin.toFinset, ENNReal.ofReal (c * intervalLip (wordMap f v) ^ t) * μH[t] E := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => by have := hL0 v; positivity),
            Finset.sum_mul]
      _ ≤ ∑ v ∈ hufin.toFinset, μH[t] (wordMap f v '' E) :=
          Finset.sum_le_sum fun v _ => himg v hEI
      _ = μH[t] (⋃ v ∈ hufin.toFinset, wordMap f v '' E) := by
          refine (measure_biUnion_finset (fun v hv v' hv' hne => ?_) fun v _ => hmeas v).symm
          refine (hdisj (hufin.mem_toFinset.mp hv) (hufin.mem_toFinset.mp hv') hne).mono ?_ ?_ <;>
            rintro _ ⟨y, hy, rfl⟩ <;> exact hball _ y (hEI hy)
      _ ≤ _ := measure_mono (iUnion₂_mono' fun v hv =>
          ⟨v, (hu (hufin.mem_toFinset.mp hv)).ge, subset_rfl⟩)
  rw [Antitone.measure_iInter (s := H)
    (fun m n hmn => iUnion₂_mono' fun w hw => ⟨w, hmn.trans hw, le_rfl⟩)
    (fun n => (MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
      hmeas w).nullMeasurableSet)
    ⟨0, ne_top_of_le_ne_top (MeasurePackingBasic.hausdorffMeasure_ne_top hα hf hK ht hdim)
      (measure_mono (iUnion₂_subset fun w _ => image_subset_iff.2 fun e he =>
        hK.wordMap_mem w (hEK he)))⟩]
  exact ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hE).trans_le
    (le_iInf hlevel)).ne'

/-- Upper regularity: `μH[t] (K ∩ B(x, R)) ≤ M R ^ t` for every closed ball. -/
theorem exists_upper_regular (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : μH[t] K ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x R : ℝ), 0 < R →
      μH[t] (K ∩ closedBall x R) ≤ ENNReal.ofReal (M * R ^ t) := by
  obtain ⟨c, hc, himg⟩ := MeasurePackingBasic.exists_le_hausdorffMeasure_image hα hf ht.le
  obtain ⟨a, b, ha, hab, hb1, hwb⟩ := exists_word_bounds fun i => (hf i).c1Branch
  have hb : 0 ≤ b := (ha.trans_le hab).le
  refine ⟨2 * 20 ^ t / c, by positivity, fun x R hR => ?_⟩
  by_contra! hlt
  set E := K ∩ closedBall x R
  have hEK : E ⊆ K := inter_subset_left
  apply measure_limsup_ne_zero hα hf hK ht hdim hpos
    (hK.isCompact.inter_right isClosed_closedBall) hEK (lt_of_le_of_lt zero_le hlt).ne'
  refine MeasurePackingDensity.hausdorffMeasure_eq_zero ht.le
    hK.isCompact.isClosed.measurableSet (MeasurePackingBasic.hausdorffMeasure_ne_top hα hf hK ht
      hdim) (fun y hy => ?_) fun y hy δ hδ => ?_
  · obtain ⟨w, _, e, he, rfl⟩ := mem_iUnion₂.mp (mem_iInter.mp hy 0)
    exact hK.wordMap_mem w (hEK he)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * R) by positivity) hb1
  obtain ⟨w, hnw, e, he, rfl⟩ := mem_iUnion₂.mp (mem_iInter.mp hy n)
  have hw0 := intervalLip_pos (fun i => (hf i).c1Branch) w
  have hwb : intervalLip (wordMap f w) ≤ b ^ n :=
    (hwb w).2.trans (pow_le_pow_of_le_one hb hb1.le hnw)
  refine ⟨2 * intervalLip (wordMap f w) * R, by positivity, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith
  calc 2 * ENNReal.ofReal ((10 * (2 * intervalLip (wordMap f w) * R)) ^ t)
      = ENNReal.ofReal (c * intervalLip (wordMap f w) ^ t) *
          ENNReal.ofReal (2 * 20 ^ t / c * R ^ t) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num), show 10 * (2 * intervalLip (wordMap f w) * R) =
            20 * intervalLip (wordMap f w) * R by ring, Real.mul_rpow (by positivity) hR.le,
          Real.mul_rpow (by norm_num) hw0.le]
        field_simp
    _ < ENNReal.ofReal (c * intervalLip (wordMap f w) ^ t) * μH[t] E :=
        (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top).mpr hlt
    _ ≤ μH[t] (wordMap f w '' E) := himg w (hEK.trans hK.subset_I)
    _ ≤ μH[t] (K ∩ closedBall (wordMap f w e) (2 * intervalLip (wordMap f w) * R)) := by
        refine measure_mono ?_
        rintro _ ⟨e', he', rfl⟩
        refine ⟨hK.wordMap_mem w (hEK he'), (lip_bound (word_contDiffOn hf w)
          (hK.subset_I he'.1) (hK.subset_I he.1)).trans ?_⟩
        have h := (dist_triangle_right e' e x).trans (add_le_add he'.2 he.2)
        rw [Real.dist_eq] at h
        nlinarith

end SmoothDimensionDrop.MeasurePackingRegular
