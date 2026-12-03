module

public import SmoothDimensionDrop.Attractor
public import SmoothDimensionDrop.Implicit

@[expose] public section

/-! Distortion and box dimension for systems of regular interval branches.
Derivatives are taken within the closed interval. Either orientation is allowed. -/

namespace SmoothDimensionDrop.IntervalGeometry

open Set Filter Topology
open scoped ENNReal ContDiff

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

private theorem zero_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
private theorem one_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem secant {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ z ∈ I, |g x - g y| = |derivWithin g I z| * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨z, hz, he⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨z, hz, by simpa only [abs_sub_comm (g y) (g x), abs_sub_comm y x] using he⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨x, hx, by simp⟩
  have hsub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope g (derivWithin g I) hlt
    (hg.continuousOn.mono hsub) (fun p hp =>
      ((hg.differentiableOn one_ne_zero) p (hsub (Ioo_subset_Icc_self hp))).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt hp.1) (hp.2.trans_le hy.2)))
  have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hder
  exact ⟨z, hsub (Ioo_subset_Icc_self hz), by
    rw [abs_sub_comm (g x), ← he, abs_mul, abs_sub_comm y]⟩

theorem lip_bound {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |g x - g y| ≤ intervalLip g * |x-y| := by
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  by_cases he : x = y
  · simp [he]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mp
  unfold intervalLip
  refine le_csSup (s := {q : ℝ | ∃ v ∈ I, ∃ w ∈ I, v ≠ w ∧ q = |g v - g w| / |v-w|}) ?_ ⟨x, hx, y, hy, he, rfl⟩
  refine ⟨(L : ℝ), ?_⟩
  rintro q ⟨v, hv, w, hw, hvw, rfl⟩
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hvw))).mpr
  simpa only [Real.dist_eq] using hL.dist_le_mul v hv w hw

theorem word_mapsTo (hf : ∀ i, RegularBranch α (f i)) (w : List ι) :
    MapsTo (wordMap f w) I I := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact (hf i).1.comp ih

theorem word_contDiffOn (hf : ∀ i, RegularBranch α (f i)) (w : List ι) :
    ContDiffOn ℝ 1 (wordMap f w) I := by
  induction w with
  | nil => exact contDiffOn_id
  | cons i w ih => exact (hf i).2.1.comp ih (word_mapsTo hf w)

theorem word_derivative (hf : ∀ i, RegularBranch α (f i)) (i : ι) (w : List ι)
    {x : ℝ} (hx : x ∈ I) :
    derivWithin (wordMap f (i :: w)) I x =
      derivWithin (f i) I (wordMap f w x) * derivWithin (wordMap f w) I x :=
  derivWithin_comp x ((hf i).2.1.differentiableOn one_ne_zero _ (word_mapsTo hf w hx))
    ((word_contDiffOn hf w).differentiableOn one_ne_zero _ hx) (word_mapsTo hf w)

theorem word_distance (hf : ∀ i, RegularBranch α (f i)) {b : ℝ} (hb : 0 ≤ b)
    (hfLip : ∀ i, intervalLip (f i) ≤ b) (w : List ι) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap f w x - wordMap f w y| ≤ b ^ w.length * |x-y| := by
  induction w with
  | nil => simp
  | cons i w ih =>
    calc |f i (wordMap f w x) - f i (wordMap f w y)|
        ≤ intervalLip (f i) * |wordMap f w x - wordMap f w y| :=
          lip_bound (hf i).2.1 (word_mapsTo hf w hx) (word_mapsTo hf w hy)
      _ ≤ b * (b ^ w.length * |x-y|) := mul_le_mul (hfLip i) ih (abs_nonneg _) hb
      _ = _ := by simp [pow_succ]; ring

/-- A nonzero continuous derivative on the compact interval is bounded away from zero.
The ratio estimate allows us to sum the distortion along a word. -/
theorem generator_bounds [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i)) :
    ∃ a b A : ℝ, 0 < a ∧ 0 ≤ b ∧ b < 1 ∧ 0 ≤ A ∧ (∀ i, intervalLip (f i) ≤ b) ∧
      (∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|) ∧
      ∀ i x, x ∈ I → ∀ y ∈ I, |derivWithin (f i) I x| ≤
        Real.exp (A * |x-y| ^ α) * |derivWithin (f i) I y| := by
  classical
  obtain ⟨H, hH⟩ := Classical.axiomOfChoice fun i => (hf i).2.2.2.2
  have hmin (i : ι) := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (((hf i).2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs)
  choose z hz hleast using hmin
  let m := fun i => |derivWithin (f i) I (z i)|
  let a := Finset.univ.inf' Finset.univ_nonempty m
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
  have ha : 0 < a := by rw [show a = m i from hi]; exact abs_pos.mpr ((hf i).2.2.1 _ (hz i))
  have hlow (i : ι) (x : ℝ) (hx : x ∈ I) : a ≤ |derivWithin (f i) I x| :=
    (Finset.inf'_le m (Finset.mem_univ i)).trans ((isMinOn_iff.mp (hleast i)) x hx)
  let b := Finset.univ.sup' Finset.univ_nonempty fun i => intervalLip (f i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => intervalLip (f i)
  have hb : 0 ≤ b := by
    have h := lip_bound (hf j).2.1 zero_I one_I
    simp at h
    rw [show b = intervalLip (f j) from hj]
    exact (abs_nonneg _).trans h
  obtain ⟨M, hM⟩ := Finite.exists_le H
  refine ⟨a,b,M / a,ha,hb,(show b < 1 by rw [show b = intervalLip (f j) from hj]; exact (hf j).2.2.2.1), div_nonneg ((hH j).1.trans (hM j)) ha.le,
    fun i => Finset.le_sup' (fun j => intervalLip (f j)) (Finset.mem_univ i), hlow, ?_⟩
  intro i x hx y hy
  let d := |x-y| ^ α
  have hd : 0 ≤ d := Real.rpow_nonneg (abs_nonneg _) _
  have hdiff : |derivWithin (f i) I x| - |derivWithin (f i) I y| ≤ M * d :=
    (abs_sub_abs_le_abs_sub _ _).trans (((hH i).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (hM i) hd))
  have hfactor : 0 ≤ M / a * d := mul_nonneg (div_nonneg ((hH i).1.trans (hM i)) ha.le) hd
  calc |derivWithin (f i) I x| ≤ |derivWithin (f i) I y| + M * d := by linarith
    _ ≤ (M/a*d + 1) * |derivWithin (f i) I y| := by
      have hmul := mul_le_mul_of_nonneg_left (hlow i y hy) hfactor
      rw [show M / a * d * a = M * d by field_simp] at hmul
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (abs_nonneg _)

/-- Adding an innermost letter contracts the Hölder error by a factor of b^α. -/
theorem word_distortion_modulus [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤
        Real.exp (C * |x-y| ^ α) * |derivWithin (wordMap f w) I y| := by
  obtain ⟨_, b, A, _, hb, hb1, hA, hLip, _, hratio⟩ := generator_bounds hf
  let C := A / (1 - b ^ α)
  have hden : 0 < 1 - b ^ α := sub_pos.mpr (Real.rpow_lt_one hb hb1 hα)
  have hC : 0 ≤ C := div_nonneg hA hden.le
  have hsum : C * (b ^ α) + A = C := by
    have he : C * (1 - b ^ α) = A := div_mul_cancel₀ _ hden.ne'
    linarith
  have h (w : List ι) : ∀ x ∈ I, ∀ y ∈ I, |derivWithin (wordMap f w) I x| ≤
      Real.exp (C * |x-y| ^ α) * |derivWithin (wordMap f w) I y| := by
    induction w using List.reverseRecOn with
    | nil =>
      intro x hx y hy
      simp only [wordMap_nil, derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx),
        derivWithin_id y I ((uniqueDiffOn_Icc zero_lt_one) y hy), abs_one, mul_one]
      exact Real.one_le_exp (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    | append_singleton w i ih =>
      intro x hx y hy
      have hchain (p : ℝ) (hp : p ∈ I) : derivWithin (wordMap f (w ++ [i])) I p =
          derivWithin (wordMap f w) I (f i p) * derivWithin (f i) I p := by
        rw [wordMap_append]
        exact derivWithin_comp p ((word_contDiffOn hf w).differentiableOn one_ne_zero _ ((hf i).1 hp))
          ((hf i).2.1.differentiableOn one_ne_zero _ hp) (hf i).1
      have hd : |f i x - f i y| ≤ b * |x-y| :=
        (lip_bound (hf i).2.1 hx hy).trans (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))
      have he : C * |f i x - f i y| ^ α + A * |x-y| ^ α ≤ C * |x-y| ^ α := by
        have hpow := Real.rpow_le_rpow (abs_nonneg _) hd hα.le
        rw [Real.mul_rpow hb (abs_nonneg _)] at hpow
        calc _ ≤ C * (b ^ α * |x-y| ^ α) + A * |x-y| ^ α := by gcongr
             _ = _ := by rw [← mul_assoc, ← add_mul, hsum]
      rw [hchain _ hx, hchain _ hy, abs_mul, abs_mul]
      calc _ ≤ (Real.exp (C * |f i x - f i y| ^ α) * |derivWithin (wordMap f w) I (f i y)|) *
            (Real.exp (A * |x-y| ^ α) * |derivWithin (f i) I y|) :=
              mul_le_mul (ih _ ((hf i).1 hx) _ ((hf i).1 hy)) (hratio i x hx y hy)
                (abs_nonneg _) (by positivity)
        _ = Real.exp (C * |f i x - f i y| ^ α + A * |x-y| ^ α) *
              (|derivWithin (wordMap f w) I (f i y)| * |derivWithin (f i) I y|) := by
              rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  exact ⟨C, hC, h⟩

theorem bounded_distortion [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y| := by
  obtain ⟨C,hC,h⟩ := word_distortion_modulus hα hf
  refine ⟨Real.exp C, Real.one_le_exp hC, fun w x hx y hy => (h w x hx y hy).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  have hxy : |x-y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩
  simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy hα.le) hC

/-- The width of a word is measured between the two endpoints of the unit interval. -/
private noncomputable def width (f : ι → ℝ → ℝ) (w : List ι) : ℝ :=
  |wordMap f w 1 - wordMap f w 0|

private theorem width_bounds (hf : ∀ i, RegularBranch α (f i)) {D : ℝ}
    (hD : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y|)
    (w : List ι) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    width f w * |x-y| ≤ D * |wordMap f w x - wordMap f w y| ∧
      |wordMap f w x - wordMap f w y| ≤ D * width f w * |x-y| := by
  obtain ⟨c, hc, h⟩ := secant (word_contDiffOn hf w) hx hy
  obtain ⟨d, hd, he⟩ := secant (word_contDiffOn hf w) one_I zero_I
  change width f w = _ at he
  simp at he
  rw [he, h, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (hD w d hd c hc) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (hD w c hc d hd) (abs_nonneg _)⟩

private theorem stopping_word {K : Set ℝ} (hK : IsAttractor f K)
    {a b D : ℝ} (ha : 0 < a) (hD : 1 ≤ D)
    (hupper : ∀ w, width f w ≤ b ^ w.length)
    (hchild : ∀ w i, width f w * a ≤ D * width f (w ++ [i])) {x r : ℝ} (N : ℕ) :
    ∀ w y, y ∈ K → wordMap f w y = x → r < D * width f w →
      b ^ (w.length + N) * D ≤ r →
      ∃ w' y', y' ∈ K ∧ wordMap f w' y' = x ∧ D * width f w' ≤ r ∧
        a * r ≤ D ^ 2 * width f w' := by
  induction N with
  | zero =>
    intro w y hy he hr hn
    simp only [Nat.add_zero] at hn
    have := mul_le_mul_of_nonneg_right (hupper w) (zero_le_one.trans hD)
    nlinarith
  | succ N ih =>
    intro w y hy he hr hn
    rw [hK.eq_iUnion] at hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    have hword : wordMap f (w ++ [i]) z = x := by rw [wordMap_append]; exact he
    by_cases hs : D * width f (w ++ [i]) ≤ r
    · refine ⟨w ++ [i], z, hz, hword, hs, ?_⟩
      have h₁ := mul_le_mul_of_nonneg_left (hchild w i) (zero_le_one.trans hD)
      nlinarith [mul_le_mul_of_nonneg_left hr.le ha.le]
    · apply ih (w ++ [i]) z hz hword (lt_of_not_ge hs)
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn

/-- A cylinder inside a ball about a point of the attractor has expansion
comparable to the ball radius on the entire interval. -/
theorem small_cylinders [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    {K : Set ℝ} (hK : IsAttractor f K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      ∃ w : List ι, MapsTo (wordMap f w) I (Metric.closedBall x r) ∧
        ∀ y ∈ I, ∀ z ∈ I, c*r*|y-z| ≤ |wordMap f w y - wordMap f w z| := by
  obtain ⟨a,b,_,ha,hb,hb1,_,hLip,hlow,_⟩ := generator_bounds hf
  obtain ⟨D,hD,hcomp⟩ := bounded_distortion hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hwidth := width_bounds hf hcomp
  have hupper (w : List ι) : width f w ≤ b ^ w.length := by
    simpa [width] using word_distance hf hb hLip w one_I zero_I
  have hchild (w : List ι) (i : ι) : width f w * a ≤ D * width f (w ++ [i]) := by
    obtain ⟨z,hz,he⟩ := secant (hf i).2.1 one_I zero_I
    simp at he
    have hw : 0 ≤ width f w := abs_nonneg _
    exact (mul_le_mul_of_nonneg_left ((hlow i z hz).trans he.ge) hw).trans
      ((hwidth w ((hf i).1 one_I) ((hf i).1 zero_I)).1)
      |>.trans_eq (by rw [width,wordMap_append]; rfl)
  refine ⟨a / D ^ 3, by positivity, ?_⟩
  intro x hx r hr hr₁
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hr hD0) hb1
  obtain ⟨w, y, hy, hxy, hw, hn⟩ := stopping_word hK ha hD hupper hchild (x := x) (r := r)
    N [] x hx rfl (by simpa [width] using hr₁.trans_le hD)
    (by simpa only [List.length_nil, zero_add] using ((lt_div_iff₀ hD0).mp hN).le)
  refine ⟨w, fun z hzI => ?_, ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, ← hxy]
    have hyI := hK.subset_I hy
    have hd : |z-y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hzI.2,hyI.1], by linarith [hyI.2,hzI.1]⟩
    exact ((hwidth w hzI hyI).2.trans (mul_le_mul hw hd (abs_nonneg _) hr.le)).trans_eq (mul_one _)
  · intro p hp q hq
    have H := (hwidth w hp hq).1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc a * r * |p-q| ≤ (D ^ 2 * width f w) * |p-q| := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
      _ = D ^ 2 * (width f w * |p-q|) := mul_assoc _ _ _
      _ ≤ D ^ 2 * (D * |wordMap f w p - wordMap f w q|) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := by ring

/-- The box and Hausdorff dimensions of every finite C^(1+α) interval attractor
coincide, including in the presence of overlaps and reversing branches. -/
theorem box_eq_dimH [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    {K : Set ℝ} (hK : IsAttractor f K) : lowerBoxDim K = dimH K ∧ upperBoxDim K = dimH K := by
  obtain ⟨c,hc,hcyl⟩ := small_cylinders hα hf hK
  have hup : upperBoxDim K ≤ dimH K := by
    apply upperBoxDim_le_dimH_of_implicit hK.isCompact hc (r₀ := 1) one_pos
    intro x hx r hr hr₁
    obtain ⟨w,hw,hbi⟩ := hcyl x hx r hr hr₁
    exact ⟨wordMap f w, fun z hz => ⟨hK.wordMap_mem w hz,hw (hK.subset_I hz)⟩,
      fun y hy z hz => hbi y (hK.subset_I hy) z (hK.subset_I hz)⟩
  have h₁ := dimH_le_lowerBoxDim K
  have h₂ := lowerBoxDim_le_upperBoxDim K
  exact ⟨le_antisymm (h₂.trans hup) h₁, le_antisymm hup (h₁.trans h₂)⟩

end SmoothDimensionDrop.IntervalGeometry
