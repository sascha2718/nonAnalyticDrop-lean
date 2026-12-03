module

public import SmoothDimensionDrop.MeasurePackingDensity

@[expose] public section

/-! Upper Ahlfors regularity of the Hausdorff measure of an attractor with positive measure
in its dimension `t`: `μH[t] (K ∩ B(x, R)) ≤ M R ^ t` for all balls. A ball violating the
bound is copied by the word maps to arbitrarily small balls of too large density about the
points of a set of positive measure, which contradicts the upper density bound. -/

namespace SmoothDimensionDrop.MeasurePackingRegular

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

omit [Fintype ι] [Nonempty ι] in
/-- A cylinder image of a subset of `I` lies in the ball of radius `‖f_w‖` about `f_w 0`. -/
theorem image_subset_closedBall (hf : ∀ i, RegularBranch α (f i)) (w : List ι) {E : Set ℝ}
    (hE : E ⊆ I) :
    wordMap f w '' E ⊆ closedBall (wordMap f w 0) (intervalLip (wordMap f w)) := by
  rintro _ ⟨e, he, rfl⟩
  rw [mem_closedBall, Real.dist_eq]
  have h := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf w) (hE he)
    (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
  have he1 : |e - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (hE he).1]
    exact (hE he).2
  calc _ ≤ intervalLip (wordMap f w) * |e - 0| := h
    _ ≤ intervalLip (wordMap f w) * 1 :=
        mul_le_mul_of_nonneg_left he1 (MeasurePackingBasic.intervalLip_wordMap_pos hf w).le
    _ = _ := mul_one _

/-- The images of `E` under the words of length `n` have total measure at least
`c₀ μ E / (10 D) ^ t`. A Vitali subfamily of the balls `B(f_w 0, ‖f_w‖)` gives disjoint
images whose enlarged balls cover `K`. -/
theorem le_measure_level (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K) {t : ℝ}
    (ht : 0 ≤ t) {D : ℝ} (hD : 0 < D)
    (hsize : ∀ (w : List ι), ∀ x ∈ I, ∀ y ∈ I,
      intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y|)
    {c₀ : ℝ} (hc₀ : ∀ (S : Finset (List ι)) (x r : List ι → ℝ), (∀ i ∈ S, 0 ≤ r i) →
      K ⊆ ⋃ i ∈ S, closedBall (x i) (r i) → c₀ ≤ ∑ i ∈ S, (2 * r i) ^ t)
    {E : Set ℝ} (hEc : IsCompact E) (hEK : E ⊆ K) (n : ℕ) :
    ENNReal.ofReal (c₀ / (10 * D) ^ t) * μH[t] E ≤
      μH[t] (⋃ (w : List ι) (_ : w.length = n), wordMap f w '' E) := by
  classical
  obtain ⟨_, b, _, _, hb, hb1, _, hLip, _, _⟩ := IntervalGeometry.generator_bounds hf
  have hL1 : ∀ w : List ι, intervalLip (wordMap f w) ≤ 1 := fun w =>
    (MeasurePackingBasic.intervalLip_wordMap_le_pow hf hb hLip w).trans (pow_le_one₀ hb hb1.le)
  have hL0 : ∀ w : List ι, 0 < intervalLip (wordMap f w) :=
    MeasurePackingBasic.intervalLip_wordMap_pos hf
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    {w : List ι | w.length = n} (fun w => wordMap f w 0) (fun w => intervalLip (wordMap f w)) 1
    (fun w _ => hL1 w) 5 (by norm_num)
  have hufin : u.Finite := (List.finite_length_eq ι n).subset hu
  set S := hufin.toFinset
  have hS : (S : Set (List ι)) = u := hufin.coe_toFinset
  have hKcov : K ⊆ ⋃ v ∈ S, closedBall (wordMap f v 0) (5 * intervalLip (wordMap f v)) := by
    intro x hx
    obtain ⟨w, hw, y, hy, rfl⟩ := hK.exists_word n hx
    obtain ⟨v, hv, hsub⟩ := hcov w hw
    exact mem_iUnion₂.mpr ⟨v, hufin.mem_toFinset.mpr hv,
      hsub (image_subset_closedBall hf w hK.subset_I ⟨y, hy, rfl⟩)⟩
  have hcont := hc₀ S (fun v => wordMap f v 0) (fun v => 5 * intervalLip (wordMap f v))
    (fun v _ => by have := hL0 v; positivity) hKcov
  have hdisjE : (S : Set (List ι)).PairwiseDisjoint fun v => wordMap f v '' E := by
    rw [hS]
    exact hdisj.mono_on fun v _ => image_subset_closedBall hf v (hEK.trans hK.subset_I)
  have hmeas : ∀ v ∈ S, MeasurableSet (wordMap f v '' E) := fun v _ =>
    (hEc.image_of_continuousOn ((IntervalGeometry.word_contDiffOn hf v).continuousOn.mono
      (hEK.trans hK.subset_I))).isClosed.measurableSet
  have hsum : c₀ / (10 * D) ^ t ≤ ∑ v ∈ S, (intervalLip (wordMap f v) / D) ^ t := by
    have he : ∀ v : List ι, (intervalLip (wordMap f v) / D) ^ t =
        (2 * (5 * intervalLip (wordMap f v))) ^ t / (10 * D) ^ t := fun v => by
      rw [← Real.div_rpow (by have := hL0 v; positivity) (by positivity)]
      congr 1
      field_simp
      ring
    simp_rw [he, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcont (by positivity)
  calc ENNReal.ofReal (c₀ / (10 * D) ^ t) * μH[t] E
      ≤ ENNReal.ofReal (∑ v ∈ S, (intervalLip (wordMap f v) / D) ^ t) * μH[t] E := by
        gcongr
    _ = ∑ v ∈ S, ENNReal.ofReal ((intervalLip (wordMap f v) / D) ^ t) * μH[t] E := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => by have := hL0 v; positivity),
          Finset.sum_mul]
    _ ≤ ∑ v ∈ S, μH[t] (wordMap f v '' E) :=
        Finset.sum_le_sum fun v _ => MeasurePackingBasic.le_hausdorffMeasure_wordMap_image hf hD
          ht hsize v (hEK.trans hK.subset_I)
    _ = μH[t] (⋃ v ∈ S, wordMap f v '' E) := (measure_biUnion_finset hdisjE hmeas).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun v hv =>
        subset_iUnion₂_of_subset (s := wordMap f v '' E) v (hu (hufin.mem_toFinset.mp hv))
          subset_rfl)

/-- The points lying in images `f_w '' E` for words `w` of arbitrarily large length form a
set of positive measure when `μH[t] E > 0`. -/
theorem measure_limsup_ne_zero (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : μH[t] K ≠ 0) {E : Set ℝ} (hEc : IsCompact E) (hEK : E ⊆ K) (hE : μH[t] E ≠ 0) :
    μH[t] (⋂ n : ℕ, ⋃ (w : List ι) (_ : n ≤ w.length), wordMap f w '' E) ≠ 0 := by
  obtain ⟨D, hD, hsize⟩ := MeasurePackingBasic.word_size_bounds hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨c₀, hc₀, hcont⟩ := MeasurePackingBasic.exists_content (κ := List ι) ht hpos
  have hfin := MeasurePackingBasic.hausdorffMeasure_lt_top hα hf hK ht hdim
  set H : ℕ → Set ℝ := fun n => ⋃ (w : List ι) (_ : n ≤ w.length), wordMap f w '' E with hH
  have hHK : ∀ n, H n ⊆ K := fun n => iUnion₂_subset fun w _ => by
    rintro _ ⟨e, he, rfl⟩
    exact hK.wordMap_mem w (hEK he)
  have hanti : Antitone H := fun m n hmn =>
    iUnion₂_subset fun w hw => subset_iUnion₂_of_subset (s := wordMap f w '' E) w
      (hmn.trans hw) subset_rfl
  have hmeas : ∀ n, NullMeasurableSet (H n) (μH[t]) := fun n =>
    (MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
      (hEc.image_of_continuousOn ((IntervalGeometry.word_contDiffOn hf w).continuousOn.mono
        (hEK.trans hK.subset_I))).isClosed.measurableSet).nullMeasurableSet
  have hlevel : ∀ n, ENNReal.ofReal (c₀ / (10 * D) ^ t) * μH[t] E ≤ μH[t] (H n) := fun n =>
    (le_measure_level hf hK ht.le hD0 hsize hcont hEc hEK n).trans (measure_mono
      (iUnion₂_subset fun w hw => subset_iUnion₂_of_subset (s := wordMap f w '' E) w hw.ge
        subset_rfl))
  have hc₁ : 0 < ENNReal.ofReal (c₀ / (10 * D) ^ t) * μH[t] E :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hE
  rw [hanti.measure_iInter hmeas ⟨0, ne_top_of_le_ne_top hfin.ne (measure_mono (hHK 0))⟩]
  exact (hc₁.trans_le (le_iInf hlevel)).ne'

/-- Upper regularity: `μH[t] (K ∩ B(x, R)) ≤ M R ^ t` for every closed ball. -/
theorem exists_upper_regular (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : μH[t] K ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x R : ℝ), 0 < R →
      μH[t] (K ∩ closedBall x R) ≤ ENNReal.ofReal (M * R ^ t) := by
  obtain ⟨D, hD, hsize⟩ := MeasurePackingBasic.word_size_bounds hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨_, b, _, _, hb, hb1, _, hLip, _, _⟩ := IntervalGeometry.generator_bounds hf
  have hfin := MeasurePackingBasic.hausdorffMeasure_lt_top hα hf hK ht hdim
  refine ⟨2 * (20 * D) ^ t, by positivity, fun x R hR => ?_⟩
  by_contra hlt
  push Not at hlt
  set E := K ∩ closedBall x R with hE_def
  have hEc : IsCompact E := hK.isCompact.inter_right isClosed_closedBall
  have hEK : E ⊆ K := inter_subset_left
  have hE0 : μH[t] E ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  apply measure_limsup_ne_zero hα hf hK ht hdim hpos hEc hEK hE0
  have hGK : (⋂ n : ℕ, ⋃ (w : List ι) (_ : n ≤ w.length), wordMap f w '' E) ⊆ K := by
    intro y hy
    obtain ⟨w, _, e, he, rfl⟩ := mem_iUnion₂.mp (mem_iInter.mp hy 0)
    exact hK.wordMap_mem w (hEK he)
  refine MeasurePackingDensity.hausdorffMeasure_eq_zero ht.le
    hK.isCompact.isClosed.measurableSet hfin.ne hGK ?_
  intro y hy δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * R) by positivity) hb1
  obtain ⟨w, hnw, e, he, rfl⟩ := mem_iUnion₂.mp (mem_iInter.mp hy n)
  have hw0 := MeasurePackingBasic.intervalLip_wordMap_pos hf w
  have hwb : intervalLip (wordMap f w) ≤ b ^ n :=
    (MeasurePackingBasic.intervalLip_wordMap_le_pow hf hb hLip w).trans
      (pow_le_pow_of_le_one hb hb1.le hnw)
  refine ⟨2 * intervalLip (wordMap f w) * R, by positivity, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at hn
    calc 2 * intervalLip (wordMap f w) * R = intervalLip (wordMap f w) * (2 * R) := by ring
      _ ≤ b ^ n * (2 * R) := mul_le_mul_of_nonneg_right hwb (by positivity)
      _ ≤ δ := hn.le
  · have hsub : wordMap f w '' E ⊆
        K ∩ closedBall (wordMap f w e) (2 * intervalLip (wordMap f w) * R) := by
      rintro _ ⟨e', he', rfl⟩
      refine ⟨hK.wordMap_mem w (hEK he'), ?_⟩
      rw [mem_closedBall, Real.dist_eq]
      have h1 := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf w)
        (hK.subset_I (hEK he')) (hK.subset_I (hEK he))
      have hx1 : |e' - x| ≤ R := by
        have := he'.2
        rwa [mem_closedBall, Real.dist_eq] at this
      have hx2 : |e - x| ≤ R := by
        have := he.2
        rwa [mem_closedBall, Real.dist_eq] at this
      have h2 : |e' - e| ≤ 2 * R := by
        calc |e' - e| ≤ |e' - x| + |x - e| := abs_sub_le _ _ _
          _ ≤ R + R := by rw [abs_sub_comm x e]; exact add_le_add hx1 hx2
          _ = 2 * R := by ring
      calc _ ≤ intervalLip (wordMap f w) * |e' - e| := h1
        _ ≤ intervalLip (wordMap f w) * (2 * R) := mul_le_mul_of_nonneg_left h2 hw0.le
        _ = _ := by ring
    have hlow := MeasurePackingBasic.le_hausdorffMeasure_wordMap_image hf hD0 ht.le hsize w
      (hEK.trans hK.subset_I) (E := E)
    have hc0 : ENNReal.ofReal ((intervalLip (wordMap f w) / D) ^ t) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hreal : 2 * (10 * (2 * intervalLip (wordMap f w) * R)) ^ t =
        (intervalLip (wordMap f w) / D) ^ t * (2 * (20 * D) ^ t * R ^ t) := by
      have e1 : 10 * (2 * intervalLip (wordMap f w) * R) =
          intervalLip (wordMap f w) / D * (20 * D) * R := by
        field_simp
        ring
      rw [e1, Real.mul_rpow (by positivity) hR.le, Real.mul_rpow (by positivity) (by positivity)]
      ring
    calc 2 * ENNReal.ofReal ((10 * (2 * intervalLip (wordMap f w) * R)) ^ t)
        = ENNReal.ofReal ((intervalLip (wordMap f w) / D) ^ t) *
            ENNReal.ofReal (2 * (20 * D) ^ t * R ^ t) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← hreal,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ < ENNReal.ofReal ((intervalLip (wordMap f w) / D) ^ t) * μH[t] E :=
          (ENNReal.mul_lt_mul_iff_right hc0 ENNReal.ofReal_ne_top).mpr hlt
      _ ≤ μH[t] (wordMap f w '' E) := hlow
      _ ≤ μH[t] (K ∩ closedBall (wordMap f w e) (2 * intervalLip (wordMap f w) * R)) :=
          measure_mono hsub

end SmoothDimensionDrop.MeasurePackingRegular
