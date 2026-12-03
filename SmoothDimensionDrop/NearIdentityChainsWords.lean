module

public import SmoothDimensionDrop.NearIdentityChainsReal
public import SmoothDimensionDrop.ConformalPressure

@[expose] public section

/-! Facts about word maps on `I` used by the chain argument: the mean value theorem, the
chain rule for concatenation, the sign of the derivative, comparison of derivatives with
the Lipschitz constant, short-range distortion, and cylinders of prescribed size. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set Filter Topology
open IntervalGeometry

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- The mean value theorem on `I` with the derivative within `I`, at a point between the two
given points. -/
theorem mvt {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ z ∈ uIcc x y, g y - g x = derivWithin g I z * (y - x) := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨z, hz, he⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨z, uIcc_comm x y ▸ hz, by linear_combination -he⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨x, left_mem_uIcc, by ring⟩
  have hsub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope g (derivWithin g I) hlt
    (hg.continuousOn.mono hsub) (fun p hp =>
      ((hg.differentiableOn one_ne_zero) p (hsub (Ioo_subset_Icc_self hp))).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt hp.1) (hp.2.trans_le hy.2)))
  refine ⟨z, uIcc_of_le hxy ▸ Ioo_subset_Icc_self hz, ?_⟩
  rw [hder, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]

/-- The mean value bound on a subinterval: a derivative bound on `[x, y]` (either order)
bounds the increment. -/
theorem abs_sub_le_of_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y M : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (hM : ∀ z ∈ uIcc x y, |derivWithin g I z| ≤ M) :
    |g y - g x| ≤ M * |y - x| := by
  obtain ⟨z, hz, he⟩ := mvt hg hx hy
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM z hz) (abs_nonneg _)

/-- A secant slope bound gives a bound on `intervalLip`. -/
theorem intervalLip_le_of {g : ℝ → ℝ} {B : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ B * |x - y|) : intervalLip g ≤ B := by
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h _ hx _ hy)

theorem wordMap_append_apply (U V : List ι) (x : ℝ) :
    wordMap f (U ++ V) x = wordMap f U (wordMap f V x) := by
  rw [wordMap_append]; rfl

/-- The chain rule for the concatenation of two words. -/
theorem deriv_append (hf : ∀ i, RegularBranch α (f i)) (U V : List ι) {x : ℝ} (hx : x ∈ I) :
    derivWithin (wordMap f (U ++ V)) I x =
      derivWithin (wordMap f U) I (wordMap f V x) * derivWithin (wordMap f V) I x := by
  rw [wordMap_append]
  exact derivWithin_comp x
    ((word_contDiffOn hf U).differentiableOn one_ne_zero _ (word_mapsTo hf V hx))
    ((word_contDiffOn hf V).differentiableOn one_ne_zero _ hx) (word_mapsTo hf V)

theorem deriv_nil {x : ℝ} (hx : x ∈ I) : derivWithin (wordMap f []) I x = 1 :=
  derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)

theorem deriv_ne_zero (hf : ∀ i, RegularBranch α (f i)) (V : List ι) {x : ℝ} (hx : x ∈ I) :
    derivWithin (wordMap f V) I x ≠ 0 := by
  induction V with
  | nil => rw [deriv_nil hx]; exact one_ne_zero
  | cons i V ih =>
    rw [word_derivative hf i V hx]
    exact mul_ne_zero ((hf i).2.2.1 _ (word_mapsTo hf V hx)) ih

/-- The derivative of a word map has constant sign on `I`. -/
theorem deriv_mul_pos (hf : ∀ i, RegularBranch α (f i)) (V : List ι) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : 0 < derivWithin (wordMap f V) I x * derivWithin (wordMap f V) I y := by
  by_contra hneg
  have hcont : ContinuousOn (derivWithin (wordMap f V) I) (uIcc x y) :=
    ((word_contDiffOn hf V).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).mono (uIcc_subset_Icc hx hy)
  have h0 : (0 : ℝ) ∈ uIcc (derivWithin (wordMap f V) I x) (derivWithin (wordMap f V) I y) :=
    mem_uIcc_of_mul_nonneg (by nlinarith [not_lt.mp hneg])
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hcont h0
  exact deriv_ne_zero hf V (uIcc_subset_Icc hx hy hz) hz0

/-- A word map sends a point of `[x, y]` (either order) into the interval between the images
of `x` and `y`. -/
theorem mem_uIcc_image (hf : ∀ i, RegularBranch α (f i)) (V : List ι) {x y p : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) (hp : p ∈ uIcc x y) :
    wordMap f V p ∈ uIcc (wordMap f V x) (wordMap f V y) := by
  have hpI : p ∈ I := uIcc_subset_Icc hx hy hp
  obtain ⟨z₁, hz₁, h₁⟩ := mvt (word_contDiffOn hf V) hx hpI
  obtain ⟨z₂, hz₂, h₂⟩ := mvt (word_contDiffOn hf V) hpI hy
  apply mem_uIcc_of_mul_nonneg
  rw [h₁, h₂]
  have hpos := deriv_mul_pos hf V (uIcc_subset_Icc hx hpI hz₁) (uIcc_subset_Icc hpI hy hz₂)
  have hxp : 0 ≤ (p - x) * (y - p) := by
    rcases mem_uIcc.mp hp with h | h <;> nlinarith [h.1, h.2]
  calc (0 : ℝ) ≤ (derivWithin (wordMap f V) I z₁ * derivWithin (wordMap f V) I z₂) *
        ((p - x) * (y - p)) := mul_nonneg hpos.le hxp
    _ = _ := by ring

theorem deriv_le_lip (hf : ∀ i, RegularBranch α (f i)) (V : List ι) {x : ℝ} (hx : x ∈ I) :
    |derivWithin (wordMap f V) I x| ≤ intervalLip (wordMap f V) :=
  ConformalPressure.derivative_le_lip (word_contDiffOn hf V) hx

/-- Bounded distortion compares the Lipschitz constant with the derivative at any point. -/
theorem lip_le_deriv (hf : ∀ i, RegularBranch α (f i)) {D : ℝ}
    (hD : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    (V : List ι) {x : ℝ} (hx : x ∈ I) :
    intervalLip (wordMap f V) ≤ D * |derivWithin (wordMap f V) I x| := by
  apply intervalLip_le_of
  intro p hp q hq
  obtain ⟨z, hz, he⟩ := mvt (word_contDiffOn hf V) hq hp
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hD V z (uIcc_subset_Icc hq hp hz) x hx) (abs_nonneg _)

theorem lip_pos (hf : ∀ i, RegularBranch α (f i)) (V : List ι) :
    0 < intervalLip (wordMap f V) :=
  (abs_pos.mpr (deriv_ne_zero hf V (x := 0) ⟨le_rfl, zero_le_one⟩)).trans_le
    (deriv_le_lip hf V ⟨le_rfl, zero_le_one⟩)

theorem lip_le_pow (hf : ∀ i, RegularBranch α (f i)) {b : ℝ} (hb : 0 ≤ b)
    (hfLip : ∀ i, intervalLip (f i) ≤ b) (V : List ι) :
    intervalLip (wordMap f V) ≤ b ^ V.length :=
  intervalLip_le_of fun _ hx _ hy => word_distance hf hb hfLip V hx hy

theorem lip_nil : intervalLip (wordMap f []) = 1 := by
  apply le_antisymm
  · exact intervalLip_le_of fun x _ y _ => by simp
  · have h := lip_bound (g := wordMap f []) contDiffOn_id (x := 1) (y := 0)
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    simpa using h

/-- Hölder distortion is close to one on short intervals, uniformly over all words. -/
theorem exists_short_distortion [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ℓmax : ℝ, 0 < ℓmax ∧ ℓmax ≤ 1 / 2 ∧ ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ ℓmax →
      |derivWithin (wordMap f V) I x| ≤ (1 + κ) * |derivWithin (wordMap f V) I y| := by
  obtain ⟨CH, -, hCH⟩ := word_distortion_modulus hα hf
  have hcont : ContinuousAt (fun δ : ℝ => Real.exp (CH * δ ^ α)) 0 :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)))
  have h0 : (fun δ : ℝ => Real.exp (CH * δ ^ α)) 0 < (fun _ : ℝ => 1 + κ) 0 := by
    simp [Real.zero_rpow hα.ne', hκ]
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.eventually_lt continuousAt_const h0)
  refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) one_half_pos, min_le_right _ _, ?_⟩
  intro V x hx y hy hxy
  have hd : dist |x - y| 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact lt_of_le_of_lt (hxy.trans (min_le_left _ _)) (half_lt_self hε)
  exact (hCH V x hx y hy).trans
    (mul_le_mul_of_nonneg_right (hball hd).le (abs_nonneg _))

/-- Every point of the attractor lies in a cylinder `f_c(K)` whose Lipschitz constant lies in
`(ϱ a / D, ϱ]`. -/
theorem exists_cylinder_scale [Nonempty ι] (hf : ∀ i, RegularBranch α (f i)) {K : Set ℝ}
    (hK : IsAttractor f K) {a b D : ℝ} (ha : 0 < a) (hD : 1 ≤ D) (hb : 0 ≤ b) (hb1 : b < 1)
    (hfLip : ∀ i, intervalLip (f i) ≤ b) (hlow : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    {y ϱ : ℝ} (hy : y ∈ K) (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    ∃ c : List ι, (∃ y' ∈ K, wordMap f c y' = y) ∧ ϱ * a / D < intervalLip (wordMap f c) ∧
      intervalLip (wordMap f c) ≤ ϱ := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  -- Adding a letter shrinks the Lipschitz constant by at most `a / D`.
  have hchild (c : List ι) (i : ι) :
      intervalLip (wordMap f c) * a / D ≤ intervalLip (wordMap f (c ++ [i])) := by
    have h1 := deriv_le_lip hf (c ++ [i]) h0I
    rw [deriv_append hf c [i] h0I, abs_mul] at h1
    have h2 := lip_le_deriv hf hdist c ((hf i).1 h0I)
    have h3 : a ≤ |derivWithin (wordMap f [i]) I 0| := hlow i 0 h0I
    have hwi : wordMap f [i] 0 = f i 0 := rfl
    rw [hwi] at h1
    rw [div_le_iff₀ hD0]
    calc intervalLip (wordMap f c) * a
        ≤ (D * |derivWithin (wordMap f c) I (f i 0)|) * |derivWithin (wordMap f [i]) I 0| :=
          mul_le_mul h2 h3 ha.le (by positivity)
      _ = (|derivWithin (wordMap f c) I (f i 0)| * |derivWithin (wordMap f [i]) I 0|) * D := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hD0.le
  have key : ∀ n : ℕ, ∀ c : List ι, ∀ y' ∈ K, wordMap f c y' = y →
      ϱ * a / D < intervalLip (wordMap f c) → b ^ (c.length + n) ≤ ϱ →
      ∃ c : List ι, (∃ y' ∈ K, wordMap f c y' = y) ∧ ϱ * a / D < intervalLip (wordMap f c) ∧
        intervalLip (wordMap f c) ≤ ϱ := by
    intro n
    induction n with
    | zero =>
      intro c y' hy' hcy hlow' hpow
      exact ⟨c, ⟨y', hy', hcy⟩, hlow', (lip_le_pow hf hb hfLip c).trans (by simpa using hpow)⟩
    | succ n ih =>
      intro c y' hy' hcy hlow' hpow
      by_cases hc : intervalLip (wordMap f c) ≤ ϱ
      · exact ⟨c, ⟨y', hy', hcy⟩, hlow', hc⟩
      · have hy'' := hy'
        rw [hK.eq_iUnion] at hy''
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy''
        refine ih (c ++ [i]) z hz (by rw [wordMap_append_apply]; exact hcy) ?_ ?_
        · calc ϱ * a / D < intervalLip (wordMap f c) * a / D := by
                have := not_le.mp hc
                gcongr
            _ ≤ _ := hchild c i
        · simpa [Nat.add_assoc, Nat.add_comm 1 n] using hpow
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hϱ hb1
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ha1 : a < 1 := by
    have h1 := hlow i 0 h0I
    have h2 := ConformalPressure.derivative_le_lip (hf i).2.1 h0I
    linarith [hfLip i]
  refine key n [] y hy rfl ?_ (by simpa using hn.le)
  rw [lip_nil, div_lt_one hD0]
  nlinarith

end SmoothDimensionDrop.NearIdentityChains
