module

public import SmoothDimensionDrop.ConformalPressure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! The OSC estimate above the Hausdorff dimension. In each dyadic size class
the feasible interval images are disjoint and lie close to the attractor. -/

namespace SmoothDimensionDrop.OpenSetPressure

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal

variable {ι : Type*} {f : ι → ℝ → ℝ} {α : ℝ}

private theorem word_image_disjoint {O : Set ℝ} (hO : O ⊆ I)
    (hm : ∀ i, MapsTo (f i) O O) (hinj : ∀ i, InjOn (f i) I)
    (hdis : Pairwise fun i j => Disjoint (f i '' O) (f j '' O)) :
    ∀ w v : List ι, w.length = v.length → w ≠ v →
      Disjoint (wordMap f w '' O) (wordMap f v '' O) := by
  have hw (v : List ι) : MapsTo (wordMap f v) O O := by
    induction v with
    | nil => exact mapsTo_id _
    | cons i w ih => exact (hm i).comp ih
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

private theorem cover_card {K : Set ℝ} {r s : ℝ} (hr : 0 < r)
    (hc : (Metric.externalCoveringNumber r.toNNReal K : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s))) :
    ∃ C : Finset ℝ, K ⊆ ⋃ z ∈ C, Metric.closedBall z r ∧ (C.card : ℝ) ≤ r ^ (-s) := by
  have hfin : Metric.externalCoveringNumber r.toNNReal K ≠ ⊤ := by
    intro h; simp [h] at hc
  obtain ⟨C,hC,he⟩ := BoxDim.exists_finset_isCover_card_eq hfin
  refine ⟨C, by simpa [Real.coe_toNNReal _ hr.le] using hC.subset_iUnion_closedBall, ?_⟩
  rw [← he] at hc
  simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le (-s))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hc

private theorem word_size_bounds [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w x, x ∈ I → ∀ y ∈ I,
      intervalLip (wordMap f w) * |x-y| ≤ D * |wordMap f w x - wordMap f w y| := by
  obtain ⟨D,hD,hc⟩ := IntervalGeometry.bounded_distortion hα hf
  refine ⟨D,hD,fun w x hx y hy => ?_⟩
  obtain ⟨z,hz,hz'⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hx hy
  rw [hz', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold intervalLip
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,zero_ne_one,rfl⟩
  · rintro _ ⟨p,hp,q,hq,hpq,rfl⟩
    obtain ⟨c,hc',he⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hp hq
    rw [he, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hpq))]
    exact hc w c hc' z hz

/-- At any level, the number of words with interval Lipschitz constant in (r/2,r]
is bounded by a fixed multiple of any radius-r cover cardinality of K. -/
theorem dyadic_packing [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hO : OpenSetCondition f) {K : Set ℝ} (hK : IsAttractor f K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (S : Finset (Fin n → ι)) (r : ℝ), 0 < r →
      (∀ w ∈ S, r/2 < intervalLip (wordMap f (List.ofFn w)) ∧ intervalLip (wordMap f (List.ofFn w)) ≤ r) →
      ∀ C : Finset ℝ, K ⊆ ⋃ z ∈ C, Metric.closedBall z r → (S.card : ℝ) ≤ B * C.card := by
  classical
  obtain ⟨O,ho,⟨p,hp⟩,hOI,hm,hdis⟩ := hO
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho p hp
  let q := p + δ/2
  have hpq : p < q := by dsimp [q]; linarith
  have hseg : uIcc p q ⊆ O := by
    intro z hz
    rw [uIcc_of_le hpq.le] at hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    dsimp [q] at hz
    linarith [hz.2]
  have hsub : O ⊆ I := fun z hz => Ioo_subset_Icc_self (hOI hz)
  have hinj (i : ι) : InjOn (f i) I := by
    intro x hx y hy he
    obtain ⟨z,hz,H⟩ := IntervalGeometry.secant (hf i).2.1 hx hy
    rw [he,sub_self,abs_zero] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (abs_ne_zero.mpr ((hf i).2.2.1 z hz))))
  obtain ⟨D,hD,hd⟩ := word_size_bounds hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨8 * D / (q-p), by positivity, ?_⟩
  intro n S r hr hsize C hC
  let F (w : Fin n → ι) := wordMap f (List.ofFn w)
  let U (w : Fin n → ι) := uIcc (F w p) (F w q)
  have hU (w : Fin n → ι) : U w ⊆ F w '' uIcc p q :=
    intermediate_value_uIcc ((IntervalGeometry.word_contDiffOn hf _).continuousOn.mono (hseg.trans hsub))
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
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hC (hK.wordMap_mem (List.ofFn w) hx))
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    have huI := hsub (hseg hu)
    have hxI := hK.subset_I hx
    have hdist : |u-x| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [huI.2,hxI.1], by linarith [huI.1,hxI.2]⟩
    have hLip := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf (List.ofFn w)) huI hxI
    have hl := hLip.trans (mul_le_mul (hsize w hw).2 hdist (abs_nonneg _) hr.le)
    rw [Metric.mem_closedBall, Real.dist_eq] at hz' ⊢
    have htt := abs_sub_le (F w u) (F w x) z
    change |F w u - F w x| ≤ r * 1 at hl
    change |F w x - z| ≤ r at hz'
    linarith
  have hmeasure (w : Fin n → ι) (hw : w ∈ S) : r/2*(q-p)/D ≤ volume.real (U w) := by
    change _ ≤ volume.real (uIcc (F w p) (F w q))
    rw [Real.volume_real_interval, div_le_iff₀ hD0]
    have H := hd (List.ofFn w) q (hsub (hseg right_mem_uIcc)) p (hsub hp)
    rw [abs_of_nonneg (sub_nonneg.mpr hpq.le)] at H
    exact ((mul_le_mul_of_nonneg_right (hsize w hw).1.le (sub_nonneg.mpr hpq.le)).trans H).trans_eq (mul_comm _ _)
  have H := packing S C U (R := 2*r) (by positivity) hdj (fun _ _ => isCompact_uIcc) hmeasure hcov
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hpq)]
  rw [← mul_div_assoc] at H
  have H' := (div_le_iff₀ hD0).mp H
  apply (mul_le_mul_iff_left₀ hr).mp
  linarith only [H']

/-- Sum over dyadic size classes. For each fixed class, all the words have left it
once the length is large. Its weight is bounded by a summable geometric sequence. -/
private theorem dyadic_sum_tends_zero {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (l : ∀ n, W n → ℝ) {b p s B : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (hB : 0 < B)
    (hs : 0 ≤ s) (hsp : s < p) (hl : ∀ n w, 0 < l n w ∧ l n w ≤ b^n)
    (hc : ∀ᶠ k : ℕ in atTop, ∀ n (S : Finset (W n)),
      (∀ w ∈ S, (1/2 : ℝ)^(k+1) < l n w ∧ l n w ≤ (1/2 : ℝ)^k) →
      (S.card : ℝ) ≤ B * ((1/2 : ℝ)^k)^(-s)) :
    Tendsto (fun n => ∑ w, l n w ^ p) atTop (𝓝 0) := by
  classical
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
  have hempty (n k : ℕ) (hn : b^n ≤ d^(k+1)) : S n k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w h
    exact (hw h).1.not_ge ((hl n w).2.trans hn)
  have hsum (n : ℕ) : ∑' k, Z n k = ∑ w, l n w ^ p := by
    let T := Finset.univ.image (j n)
    rw [tsum_eq_sum (s := T)]
    · exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem (j n) hw) _
    · intro k hk
      have hE : S n k = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w h
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      simp [Z,hE]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hb hb₁
  have hlim (k : ℕ) : Tendsto (fun n => Z n k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr' _
    filter_upwards [ht.eventually_le_const (pow_pos hd (k+1))] with n hn
    simp [Z, hempty n k hn]
  obtain ⟨k₀,hc₀⟩ := eventually_atTop.mp hc
  let ratio := d ^ (p-s)
  have hr : 0 < ratio := Real.rpow_pos_of_pos hd _
  have hr₁ : ratio < 1 := Real.rpow_lt_one hd.le hd₁ (sub_pos.mpr hsp)
  have hdom : ∀ᶠ n in atTop, ∀ k, ‖Z n k‖ ≤ B * ratio^k := by
    filter_upwards [ht.eventually_le_const (pow_pos hd k₀)] with n hn
    intro k
    by_cases hk : k₀ ≤ k
    · have hcard := hc₀ k hk n (S n k) (fun w hw' => hw hw')
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Z n k from Finset.sum_nonneg (fun w _ => (Real.rpow_pos_of_pos (hl n w).1 _).le))]
      calc Z n k ≤ ∑ _w ∈ S n k, (d^k)^p :=
            Finset.sum_le_sum (fun w h => Real.rpow_le_rpow (hl n w).1.le (hw h).2 hp.le)
        _ = (S n k).card * (d^k)^p := by simp
        _ ≤ (B * (d^k)^(-s)) * (d^k)^p := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (pow_nonneg hd.le _) _)
        _ = B * ratio^k := by
          rw [mul_assoc, ← Real.rpow_add (pow_pos hd _), Real.rpow_pow_comm hd.le]
          congr 2; ring
    · have hpow : d^k₀ ≤ d^(k+1) := pow_le_pow_of_le_one hd.le hd₁.le (by omega)
      simp only [Z,hempty n k (hn.trans hpow),Finset.sum_empty,norm_zero]
      exact mul_nonneg hB.le (pow_nonneg hr.le _)
  have H := tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one hr.le hr₁).mul_left B)
    hlim hdom
  simpa only [tsum_zero, hsum] using H

theorem partition_tends_zero [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) (hO : OpenSetCondition f) {K : Set ℝ} (hK : IsAttractor f K)
    {q : ℝ} (hKq : dimH K < ENNReal.ofReal q) :
    Tendsto (fun n : ℕ => ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ q) atTop (𝓝 0) := by
  classical
  have hbox := (IntervalGeometry.box_eq_dimH hα hf hK).2
  rw [← hbox, upperBoxDim] at hKq
  obtain ⟨s,hs⟩ := iInf_lt_iff.mp hKq
  obtain ⟨hsK,hsq⟩ := iInf_lt_iff.mp hs
  have hq : (s : ℝ) < q := by
    have hh := ENNReal.toReal_lt_toReal (a := (s : ℝ≥0∞)) (b := ENNReal.ofReal q)
      ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (zero_le.trans_lt hsq)).le] using hh.mpr hsq
  obtain ⟨a,b,_,ha,hb,hb₁,_,hLip,hlow,_⟩ := IntervalGeometry.generator_bounds hf
  obtain ⟨B,hB,hpack⟩ := dyadic_packing hα hf hO hK
  have hi (i : ι) : InjOn (f i) I := by
    intro x hx y hy he
    obtain ⟨z,hz,H⟩ := IntervalGeometry.secant (hf i).2.1 hx hy
    rw [he,sub_self,abs_zero] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left ((ha.trans_le (hlow i z hz)).ne')))
  have hword (w : List ι) : InjOn (wordMap f w) I := by
    induction w with
    | nil => exact injOn_id I
    | cons i w ih => exact (hi i).comp ih (IntervalGeometry.word_mapsTo hf w)
  apply dyadic_sum_tends_zero (b := b) (s := (s : ℝ)) (B := B) _ hb hb₁ hB s.2 hq
  · intro n w
    let G := wordMap f (List.ofFn w)
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    have h := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf (List.ofFn w)) h1 h0
    simp only [sub_zero,abs_one,mul_one] at h
    refine ⟨(abs_pos.mpr (sub_ne_zero.mpr (fun he => one_ne_zero (hword _ h1 h0 he)))).trans_le h, ?_⟩
    apply csSup_le
    · exact ⟨_, 0,h0,1,h1,zero_ne_one,rfl⟩
    · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
      apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr
      simpa using IntervalGeometry.word_distance hf hb hLip (List.ofFn w) hx hy
  · have hpow : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun k => pow_pos (by norm_num) k⟩
    filter_upwards [hpow.eventually hsK] with k hk
    intro n S hS
    obtain ⟨C,hC,hcard⟩ := cover_card (pow_pos (by norm_num) k) hk
    apply (hpack n S _ (pow_pos (by norm_num) k) _ C hC).trans (mul_le_mul_of_nonneg_left hcard hB.le)
    intro w hw
    exact ⟨by simpa [pow_succ, div_eq_mul_inv] using (hS w hw).1, (hS w hw).2⟩

end SmoothDimensionDrop.OpenSetPressure
