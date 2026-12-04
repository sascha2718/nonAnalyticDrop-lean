module

public import SmoothDimensionDrop.IntervalGeometry
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! Decay of the partition sums above the Hausdorff dimension under the open set condition.
In each dyadic size class the interval images of a segment of the open set are disjoint and lie
close to the attractor. -/

namespace SmoothDimensionDrop.OpenSetPressure

open Filter Set MeasureTheory Topology IntervalGeometry

variable {ι : Type*} {f : ι → ℝ → ℝ} {α : ℝ}

/-- The open set condition for interval generators. -/
def OpenSetCondition (f : ι → ℝ → ℝ) : Prop :=
  ∃ O : Set ℝ, IsOpen O ∧ O.Nonempty ∧ O ⊆ I ∧
    (∀ i, MapsTo (f i) O O) ∧ Pairwise (fun i j => Disjoint (f i '' O) (f j '' O))

private theorem word_image_disjoint {O : Set ℝ} (hO : O ⊆ I)
    (hm : ∀ i, MapsTo (f i) O O) (hinj : ∀ i, InjOn (f i) I)
    (hdis : Pairwise fun i j => Disjoint (f i '' O) (f j '' O)) :
    ∀ w v : List ι, w.length = v.length → w ≠ v →
      Disjoint (wordMap f w '' O) (wordMap f v '' O) := by
  have hw := mapsTo_wordMap hm
  intro w
  induction w with
  | nil => intro v he hn; exact (hn ((List.length_eq_zero_iff.mp he.symm).symm)).elim
  | cons i w ih =>
    rintro (_ | ⟨j,v⟩) hlen hne
    · simp at hlen
    by_cases hij : i = j
    · subst j
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
      have he := hinj i (hO (hw v hy)) (hO (hw w hx)) h
      have htail := ih v (by simpa using hlen) (fun h => hne (h ▸ rfl))
      exact Set.disjoint_left.mp htail ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    · apply (hdis hij).mono
      · rintro z ⟨x,hx,he⟩; exact ⟨_,hw w hx,he⟩
      · rintro z ⟨x,hx,he⟩; exact ⟨_,hw v hx,he⟩

/-- Compare disjoint intervals of one size with a finite cover of their union. -/
private theorem packing {A : Type*} (S : Finset A) (C : Finset ℝ) (U : A → Set ℝ)
    {d R : ℝ} (hR : 0 ≤ R) (hs : (S : Set A).PairwiseDisjoint U)
    (hU : ∀ i ∈ S, IsCompact (U i)) (hl : ∀ i ∈ S, d ≤ volume.real (U i))
    (hc : (⋃ i ∈ S, U i) ⊆ ⋃ z ∈ C, Metric.closedBall z R) :
    S.card * d ≤ C.card * (2*R) := by
  calc (S.card : ℝ) * d = ∑ _i ∈ S, d := by simp
    _ ≤ ∑ i ∈ S, volume.real (U i) := Finset.sum_le_sum hl
    _ = volume.real (⋃ i ∈ S, U i) :=
      (measureReal_biUnion_finset hs (fun i hi => (hU i hi).measurableSet)
        (fun i hi => (hU i hi).measure_lt_top.ne)).symm
    _ ≤ volume.real (⋃ z ∈ C, Metric.closedBall z R) := measureReal_mono hc
      ((C.finite_toSet.isCompact_biUnion fun z _ => isCompact_closedBall z R).measure_lt_top.ne)
    _ ≤ ∑ z ∈ C, volume.real (Metric.closedBall z R) := measureReal_biUnion_finset_le C _
    _ = _ := by simp [Real.volume_real_closedBall hR]

/-- At any level, the number of words with interval Lipschitz constant in `(r/2, r]` is bounded
by a fixed multiple of the cardinality of any set within distance `r` of every point of `K`. -/
theorem dyadic_packing [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hO : OpenSetCondition f) {K : Set ℝ} (hK : IsAttractor f K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (S : Finset (Fin n → ι)) (r : ℝ), 0 < r →
      (∀ w ∈ S, r/2 < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ r) →
      ∀ C : Finset ℝ, (∀ x ∈ K, ∃ z ∈ C, |x - z| ≤ r) → (S.card : ℝ) ≤ B * C.card := by
  obtain ⟨O,ho,⟨p,hp⟩,hsub,hm,hdis⟩ := hO
  obtain ⟨q,hpq,hseg⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds hp))
  rw [← uIcc_of_le hpq.le] at hseg
  have hinj (i : ι) : InjOn (f i) I := injOn_of_deriv (hf i).2.1 (hf i).2.2.1
  obtain ⟨D,hD,hd⟩ := bounded_distortion hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨8 * D / (q-p), by positivity, fun n S r hr hsize C hC => ?_⟩
  let F (w : Fin n → ι) := wordMap f (List.ofFn w)
  let U (w : Fin n → ι) := uIcc (F w p) (F w q)
  have hU (w : Fin n → ι) : U w ⊆ F w '' uIcc p q :=
    intermediate_value_uIcc ((word_contDiffOn hf _).continuousOn.mono (hseg.trans hsub))
  have hdj : (S : Set (Fin n → ι)).PairwiseDisjoint U := by
    intro w _ v _ hne
    have H := word_image_disjoint hsub hm hinj hdis (List.ofFn w) (List.ofFn v)
      (by simp) (fun h => hne (List.ofFn_injective h))
    exact H.mono ((hU w).trans (image_mono hseg)) ((hU v).trans (image_mono hseg))
  obtain ⟨x,hx⟩ := hK.nonempty
  have hcov : (⋃ w ∈ S, U w) ⊆ ⋃ z ∈ C, Metric.closedBall z (2*r) := by
    intro y hy
    obtain ⟨w,hw,hwy⟩ := mem_iUnion₂.mp hy
    obtain ⟨u,hu,rfl⟩ := hU w hwy
    obtain ⟨z,hz,hz'⟩ := hC _ (hK.wordMap_mem (List.ofFn w) hx)
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    have huI := hsub (hseg hu)
    have hxI := hK.subset_I hx
    have hl := (lip_bound (word_contDiffOn hf (List.ofFn w)) huI hxI).trans
      (mul_le_mul (hsize w hw).2 (Real.dist_le_of_mem_Icc_01 huI hxI) (abs_nonneg _) hr.le)
    rw [Metric.mem_closedBall, Real.dist_eq]
    have htt := abs_sub_le (F w u) (F w x) z
    change |F w u - F w x| ≤ r * 1 at hl
    change |F w x - z| ≤ r at hz'
    linarith
  have hmeasure (w : Fin n → ι) (hw : w ∈ S) : r/2*(q-p)/D ≤ volume.real (U w) := by
    change _ ≤ volume.real (uIcc (F w p) (F w q))
    have H := lip_mul_le hf hd (List.ofFn w) (hsub (hseg right_mem_uIcc)) (hsub hp)
    rw [abs_of_nonneg (sub_nonneg.mpr hpq.le)] at H
    rw [Real.volume_real_interval, div_le_iff₀ hD0]
    exact ((mul_le_mul_of_nonneg_right (hsize w hw).1.le (sub_nonneg.mpr hpq.le)).trans
      H).trans_eq (mul_comm _ _)
  have H := packing S C U (R := 2*r) (by positivity) hdj (fun _ _ => isCompact_uIcc) hmeasure hcov
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hpq)]
  rw [← mul_div_assoc, div_le_iff₀ hD0] at H
  nlinarith

/-- Sum over dyadic size classes. For each fixed class, all the words have left it
once the length is large. Its weight is bounded by a summable geometric sequence. -/
private theorem dyadic_sum_tends_zero {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (l : ∀ n, W n → ℝ) {b p s B : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1)
    (hs : 0 ≤ s) (hsp : s < p) (hl : ∀ n w, 0 < l n w ∧ l n w ≤ b^n)
    (hc : ∀ (k n : ℕ) (S : Finset (W n)),
      (∀ w ∈ S, (1/2 : ℝ)^(k+1) < l n w ∧ l n w ≤ (1/2 : ℝ)^k) →
      (S.card : ℝ) ≤ B * ((1/2 : ℝ)^k)^(-s)) :
    Tendsto (fun n => ∑ w, l n w ^ p) atTop (𝓝 0) := by
  let d : ℝ := 1/2
  have hd : 0 < d := by norm_num [d]
  have hd₁ : d < 1 := by norm_num [d]
  have hp := hs.trans_lt hsp
  choose j hj using fun n w => exists_nat_pow_near_of_lt_one (hl n w).1
    ((hl n w).2.trans (pow_le_one₀ hb hb₁.le)) hd hd₁
  let S (n k : ℕ) := Finset.univ.filter fun w : W n => j n w = k
  let Z (n k : ℕ) := ∑ w ∈ S n k, l n w ^ p
  have hw {n k : ℕ} {w : W n} (h : w ∈ S n k) : d^(k+1) < l n w ∧ l n w ≤ d^k := by
    have he : j n w = k := (Finset.mem_filter.mp h).2
    simpa only [← he] using hj n w
  have hempty (n k : ℕ) (hn : b^n ≤ d^(k+1)) : S n k = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w h => (hw h).1.not_ge ((hl n w).2.trans hn)
  have hsum (n : ℕ) : ∑' k, Z n k = ∑ w, l n w ^ p := by
    let T := Finset.univ.image (j n)
    rw [tsum_eq_sum (s := T)]
    · exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem (j n) hw) _
    · intro k hk
      have hE : S n k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w h =>
        hk (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      simp [Z,hE]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hb hb₁
  have hlim (k : ℕ) : Tendsto (fun n => Z n k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr' _
    filter_upwards [ht.eventually_le_const (pow_pos hd (k+1))] with n hn
    simp [Z, hempty n k hn]
  let ratio := d ^ (p-s)
  have hr : 0 < ratio := Real.rpow_pos_of_pos hd _
  have hr₁ : ratio < 1 := Real.rpow_lt_one hd.le hd₁ (sub_pos.mpr hsp)
  have hdom (n k : ℕ) : ‖Z n k‖ ≤ B * ratio^k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun w _ =>
      (Real.rpow_pos_of_pos (hl n w).1 _).le)]
    calc Z n k ≤ ∑ _w ∈ S n k, (d^k)^p :=
          Finset.sum_le_sum (fun w h => Real.rpow_le_rpow (hl n w).1.le (hw h).2 hp.le)
      _ = (S n k).card * (d^k)^p := by simp
      _ ≤ (B * (d^k)^(-s)) * (d^k)^p := mul_le_mul_of_nonneg_right
          (hc k n (S n k) fun w hw' => hw hw') (Real.rpow_nonneg (pow_nonneg hd.le _) _)
      _ = B * ratio^k := by
        rw [mul_assoc, ← Real.rpow_add (pow_pos hd _), Real.rpow_pow_comm hd.le]
        congr 2; ring
  have H := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hr.le hr₁).mul_left B) hlim (Eventually.of_forall hdom)
  simpa only [tsum_zero, hsum] using H

theorem partition_tends_zero [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) (hO : OpenSetCondition f) {K : Set ℝ}
    (hK : IsAttractor f K) {q : ℝ} (hKq : dimH K < ENNReal.ofReal q) :
    Tendsto (fun n : ℕ => ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ q) atTop
      (𝓝 0) := by
  obtain ⟨s,hs,hKs,hsq⟩ := ENNReal.lt_iff_exists_real_btwn.mp hKq
  have hq : s < q := (ENNReal.ofReal_lt_ofReal_iff'.mp hsq).1
  obtain ⟨C,hC⟩ := exists_cover hα hf hK hs hKs.le
  obtain ⟨a,b,ha,hab,hb₁,hw⟩ := exists_word_bounds fun i => (hf i).c1Branch
  obtain ⟨B,hB,hpack⟩ := dyadic_packing hα hf hO hK
  apply dyadic_sum_tends_zero (b := b) (s := s) (B := B * C) _ (ha.le.trans hab) hb₁ hs hq
  · intro n w
    have h := hw (List.ofFn w)
    rw [List.length_ofFn] at h
    exact ⟨(pow_pos ha n).trans_le h.1, h.2⟩
  · intro k n S hS
    obtain ⟨Z,hZ,hcov⟩ := hC ((1/2 : ℝ)^k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    refine (hpack n S _ (pow_pos (by norm_num) k) (fun w hw => ⟨by simpa [pow_succ,
      div_eq_mul_inv] using (hS w hw).1, (hS w hw).2⟩) Z hcov).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hZ

end SmoothDimensionDrop.OpenSetPressure
