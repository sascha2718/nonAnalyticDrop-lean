module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Stability under `C¹` perturbations of a regular interval system, measured in the uniform `C¹`
neighbourhood `Within`: values and derivatives of a fixed word, open covers of the attractor,
and strict lower dimension estimates. A finite
collection of well-separated cylinders still gives a lower bound after a `C¹` perturbation. -/

namespace SmoothDimensionDrop.DimensionStability

open Filter Metric
open scoped ENNReal NNReal

variable {ι : Type*} {f : ι → ℝ → ℝ}

/-- Supremum bounds on both the functions and their derivatives on I. -/
def Within (g h : ι → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ i x, x ∈ I → |g i x - h i x| ≤ δ ∧ |derivWithin (g i) I x - derivWithin (h i) I x| ≤ δ

theorem within_mono {g : ι → ℝ → ℝ} {r s : ℝ} (H : Within g f r) (hrs : r ≤ s) :
    Within g f s := fun i x hx => ⟨(H i x hx).1.trans hrs,(H i x hx).2.trans hrs⟩

/-- Evaluation of a fixed finite word is continuous in the uniform C¹ norm on the interval. -/
theorem word_continuous (hf : ∀ i, RegularBranch 1 (f i)) (w : List ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch 1 (g i)) → Within g f δ →
      ∀ x ∈ I, |wordMap g w x - wordMap f w x| ≤ ε ∧
        |derivWithin (wordMap g w) I x - derivWithin (wordMap f w) I x| ≤ ε := by
  induction w generalizing ε with
  | nil => exact ⟨1,one_pos,fun _ _ _ _ _ => by simp [hε.le]⟩
  | cons i w ih =>
    have hsmall : 0 < ε/4 := by positivity
    have hc := (hf i).2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ hsmall
    obtain ⟨d,hd,hw⟩ := ih (lt_min (half_pos hη) hsmall)
    refine ⟨min d (ε/4),lt_min hd hsmall,fun g hg hgf x hx => ?_⟩
    obtain ⟨hv,hdw⟩ := hw g hg (within_mono hgf (min_le_left _ _)) x hx
    let y := wordMap g w x
    let z := wordMap f w x
    have hy : y ∈ I := IntervalGeometry.word_mapsTo hg w hx
    have hz : z ∈ I := IntervalGeometry.word_mapsTo hf w hx
    have hyz : |y-z| ≤ ε/4 := hv.trans (min_le_right _ _)
    have hdz := hmod y hy z hz (by rw [Real.dist_eq]; linarith [min_le_left (η/2) (ε/4)])
    have hgen := within_mono hgf (min_le_right _ _) i y hy
    have hb := (IntervalGeometry.derivative_le_lip (hf i).2.1 hz).trans (hf i).2.2.2.1.le
    have hl := (IntervalGeometry.lip_bound (hf i).2.1 hy hz).trans
      (mul_le_mul (hf i).2.2.2.1.le hyz (abs_nonneg _) zero_le_one)
    rw [Real.dist_eq] at hdz
    constructor
    · change |g i y - f i z| ≤ ε
      linarith [abs_sub_le (g i y) (f i y) (f i z),hgen.1]
    · rw [IntervalGeometry.word_derivative hg _ _ hx, IntervalGeometry.word_derivative hf _ _ hx]
      let a := derivWithin (g i) I y
      let b := derivWithin (f i) I z
      let u := derivWithin (wordMap g w) I x
      let v := derivWithin (wordMap f w) I x
      change |a*u-b*v| ≤ ε
      have h1 := mul_le_mul_of_nonneg_left ((IntervalGeometry.derivative_le_lip
        (IntervalGeometry.word_contDiffOn hg w) hx).trans
          (IntervalGeometry.intervalLip_le_one (fun i => (hg i).c1Branch) w)) (abs_nonneg (a-b))
      have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg (u-v))
      rw [show a*u-b*v = (a-b)*u + b*(u-v) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [abs_sub_le a (derivWithin (f i) I y) b,hgen.2,hdw.trans (min_le_right _ _)]

/-- An open cover of the attractor persists for nearby generators. -/
theorem open_cover_persists [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch 1 (f i))
    {K O : Set ℝ} (hK : IsAttractor f K) (ho : IsOpen O) (hKO : K ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch 1 (g i)) → Within g f δ →
      ∀ K', IsAttractor g K' → K' ⊆ O := by
  obtain ⟨ε,hε,ht⟩ := hK.isCompact.exists_thickening_subset_open ho hKO
  obtain ⟨_,b,_,hb,hb1,hLip,_⟩ := IntervalGeometry.generator_bounds fun i => (hf i).c1Branch
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hb1
  choose d hd hcont using fun w : Fin n → ι => word_continuous hf (List.ofFn w) (half_pos hε)
  classical
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  obtain ⟨j,_,heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  refine ⟨δ, by rw [show δ = d j from heq]; exact hd _,?_⟩
  intro g hg hgf K' hK' x hx
  obtain ⟨w,hw,y,hy,rfl⟩ := hK'.exists_word n hx
  obtain ⟨z,hz⟩ := hK.nonempty
  subst n
  have hword := hcont w.get g hg
    (fun j x hx => ⟨(hgf j x hx).1.trans (Finset.inf'_le d (Finset.mem_univ _)),
      (hgf j x hx).2.trans (Finset.inf'_le d (Finset.mem_univ _))⟩) y (hK'.subset_I hy)
  simp only [List.ofFn_get] at hword
  apply ht
  apply mem_thickening_iff.mpr
  refine ⟨_,hK.wordMap_mem w hz,?_⟩
  apply (dist_triangle _ (wordMap f w y) _).trans_lt
  rw [Real.dist_eq,Real.dist_eq]
  have hdist := IntervalGeometry.word_distance hf hLip w (hK'.subset_I hy) (hK.subset_I hz)
  linarith [hword.1, hdist.trans (mul_le_mul_of_nonneg_left
    (Real.dist_le_of_mem_Icc_01 (hK'.subset_I hy) (hK.subset_I hz)) (pow_nonneg hb w.length))]

/-- A strict dimension lower bound persists throughout a C¹ neighbourhood of a
regular interval system. This is the lower semicontinuity used in the final induction. -/
theorem lower_bound_persists [Fintype ι] [Nonempty ι]
    (hf : ∀ i, RegularBranch 1 (f i)) {K : Set ℝ} (hK : IsAttractor f K)
    {v : ℝ≥0} (hv : 0 < v) (hKdim : (v : ℝ≥0∞) < dimH K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch 1 (g i)) →
      Within g f δ → ∀ K' : Set ℝ, IsAttractor g K' → (v : ℝ≥0∞) ≤ dimH K' := by
  have key (c : ℝ) (hc : 0 < c) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c*r < 1 ∧ ∃ F : Finset ℝ,
      (F : Set ℝ) ⊆ K ∧ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4*r < |x-y|) ∧ 1 < F.card * (c*r)^(v : ℝ) := by
    by_contra! hn
    refine hKdim.not_ge (dimH_le_of_hausdorffMeasure_ne_top (Covers.hausdorffMeasure_ne_top
      (C := (c/4)^(-(v : ℝ))) v.2 (Eventually.frequently ?_)))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 4 (4/c) by positivity)] with R ⟨hR,hmax⟩
    have hh₁ : R/4 < 1 := by linarith [hmax.trans_le (min_le_left _ _)]
    have hh₂ : c*(R/4) < 1 := by
      have H := (lt_div_iff₀ hc).mp (hmax.trans_le (min_le_right _ _)); linarith
    obtain ⟨Z,hZ,hcov⟩ := Covers.exists_cover (A := K) (n := ⌊(c*(R/4))^(-(v : ℝ))⌋₊) hR.le
      fun F hF hsep => Nat.le_floor (by
        rw [Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ (by positivity)]
        exact hn (R/4) (by positivity) hh₁ hh₂ F hF fun x hx y hy hxy => by
          linarith [hsep x hx y hy hxy])
    refine ⟨Z,?_,hcov⟩
    calc (Z.card : ℝ) * R^(v : ℝ) ≤ (c*(R/4))^(-(v : ℝ)) * R^(v : ℝ) := by
          gcongr; exact (Nat.cast_le.mpr hZ).trans (Nat.floor_le (by positivity))
      _ = _ := by rw [show c*(R/4) = c/4*R by ring, Real.mul_rpow (by positivity) hR.le,
          mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one]
  obtain ⟨c,hc,hcyl⟩ := IntervalGeometry.small_cylinders one_pos hf hK
  obtain ⟨r,hr,hr₁,hρ₁,F,hFK,hsep,hcard⟩ := key (c/2) (half_pos hc)
  have : Nonempty F :=
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => by norm_num [h] at hcard)).to_subtype
  have hρ : 0 < c/2*r := mul_pos (half_pos hc) hr
  choose w hmaps hexp using fun i : F => hcyl i (hFK i.2) r hr hr₁
  choose d hd hclose using fun i : F => word_continuous hf (w i) (lt_min (half_pos hr) hρ)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d,(Finset.lt_inf'_iff _).mpr fun i _ => hd i,
    fun g hg hgf K' hK' => ?_⟩
  have H (i : F) (x : ℝ) (hx : x ∈ I) :=
    hclose i g hg (within_mono hgf (Finset.inf'_le d (Finset.mem_univ i))) x hx
  have hball (i : F) (x : ℝ) (hx : x ∈ I) : dist (wordMap g (w i) x) (i : ℝ) ≤ r/2 + r := by
    apply (dist_triangle _ (wordMap f (w i) x) _).trans
    exact add_le_add (by simpa [Real.dist_eq] using (H i x hx).1.trans (min_le_left _ _))
      (hmaps i hx)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  apply Implicit.hausdorffMeasure_ne_zero (ι := F) hK'.isCompact hK'.nonempty
    (g := fun i => wordMap g (w i)) (η := r) hρ hρ₁ hr hv (by simpa using hcard.le)
    (fun i _ hx => hK'.wordMap_mem (w i) hx)
  · intro i y hy z hz
    have hcy := IntervalGeometry.word_contDiffOn hg (w i)
    have hcf := IntervalGeometry.word_contDiffOn hf (w i)
    let A := wordMap g (w i)
    let B := wordMap f (w i)
    obtain ⟨p,hp,he⟩ :=
      IntervalGeometry.secant (hcy.sub hcf) (hK'.subset_I hy) (hK'.subset_I hz)
    rw [derivWithin_fun_sub (hcy.differentiableOn one_ne_zero _ hp)
      (hcf.differentiableOn one_ne_zero _ hp)] at he
    have hdx : |(A y - B y) - (A z - B z)| ≤ c/2*r * |y-z| := he.trans_le
      (mul_le_mul_of_nonneg_right ((H i p hp).2.trans (min_le_right _ _)) (abs_nonneg _))
    have hold : c*r*|y-z| ≤ |B y-B z| := hexp i y (hK'.subset_I hy) z (hK'.subset_I hz)
    have ht := abs_sub_abs_le_abs_sub (B y - B z) (A y - A z)
    rw [show B y - B z - (A y - A z) = -((A y - B y) - (A z - B z)) by ring, abs_neg] at ht
    change c/2*r*|y-z| ≤ |A y-A z|
    linarith
  · intro i j hij y hy z hz
    have h := hsep i i.2 j j.2 (fun he => hij (Subtype.ext he))
    rw [← Real.dist_eq] at h ⊢
    linarith [dist_triangle4 (i : ℝ) (wordMap g (w i) y) (wordMap g (w j) z) j,
      dist_comm (i : ℝ) (wordMap g (w i) y),hball i y (hK'.subset_I hy),hball j z (hK'.subset_I hz)]

end SmoothDimensionDrop.DimensionStability
