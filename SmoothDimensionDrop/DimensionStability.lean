module

public import SmoothDimensionDrop.Stages
public import SmoothDimensionDrop.ConformalPressure

@[expose] public section

/-! Stability of strict lower dimension estimates. A finite collection of
well-separated cylinders still gives a lower bound after a C¹ perturbation. -/

namespace SmoothDimensionDrop.DimensionStability

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

private theorem derivative_bound (hf : ∀ i, RegularBranch α (f i)) (w : List ι)
    {x : ℝ} (hx : x ∈ I) : |derivWithin (wordMap f w) I x| ≤ 1 := by
  induction w with
  | nil => simp [derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) _ hx)]
  | cons i w ih =>
    rw [IntervalGeometry.word_derivative hf _ _ hx, abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul ((ConformalPressure.derivative_le_lip (hf i).2.1
            (IntervalGeometry.word_mapsTo hf w hx)).trans (hf i).2.2.2.1.le) ih (abs_nonneg _) zero_le_one
         _ = _ := one_mul _

/-- Evaluation of a fixed finite word is continuous in the uniform C¹ norm on the interval. -/
theorem word_continuous (hf : ∀ i, RegularBranch α (f i)) (w : List ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch α (g i)) → Stages.Within g f δ →
      ∀ x ∈ I, |wordMap g w x - wordMap f w x| ≤ ε ∧
        |derivWithin (wordMap g w) I x - derivWithin (wordMap f w) I x| ≤ ε := by
  induction w generalizing ε with
  | nil => exact ⟨1,one_pos,fun _ _ _ _ _ => by simp [hε.le]⟩
  | cons i w ih =>
    have hsmall : 0 < ε/4 := by positivity
    have hc := (hf i).2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ hsmall
    obtain ⟨d,hd,hw⟩ := ih (lt_min (half_pos hη) hsmall)
    refine ⟨min d (ε/4),lt_min hd hsmall,?_⟩
    intro g hg hgf x hx
    have hgf' : Stages.Within g f d := fun j y hy => ⟨((hgf j y hy).1.trans (min_le_left _ _)),
      ((hgf j y hy).2.trans (min_le_left _ _))⟩
    obtain ⟨hv,hdw⟩ := hw g hg hgf' x hx
    let y := wordMap g w x
    let z := wordMap f w x
    have hy : y ∈ I := IntervalGeometry.word_mapsTo hg w hx
    have hz : z ∈ I := IntervalGeometry.word_mapsTo hf w hx
    have hdz : |derivWithin (f i) I y - derivWithin (f i) I z| < ε/4 := by
      apply hmod y hy z hz
      rw [Real.dist_eq]
      exact (hv.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
    have hyz : |y-z| ≤ ε/4 := hv.trans (min_le_right _ _)
    have hgen := hgf i y hy
    have hnew : |derivWithin (g i) I y - derivWithin (f i) I z| ≤ ε/2 :=
      (abs_sub_le _ (derivWithin (f i) I y) _).trans (by linarith [hgen.2.trans (min_le_right _ _),hdz])
    constructor
    · calc |g i y - f i z| ≤ |g i y - f i y| + |f i y - f i z| := abs_sub_le _ _ _
        _ ≤ ε/4 + 1 * (ε/4) := add_le_add (hgen.1.trans (min_le_right _ _))
          ((IntervalGeometry.lip_bound (hf i).2.1 hy hz).trans (mul_le_mul (hf i).2.2.2.1.le hyz (abs_nonneg _) zero_le_one))
        _ ≤ _ := by linarith
    · rw [IntervalGeometry.word_derivative hg _ _ hx, IntervalGeometry.word_derivative hf _ _ hx]
      let a := derivWithin (g i) I y
      let b := derivWithin (f i) I z
      let u := derivWithin (wordMap g w) I x
      let v := derivWithin (wordMap f w) I x
      change |a*u-b*v| ≤ ε
      rw [show a*u-b*v = (a-b)*u + b*(u-v) by ring]
      calc _ ≤ |(a-b)*u| + |b*(u-v)| := abs_add_le _ _
        _ ≤ (ε/2)*1 + 1*(ε/4) := by
          rw [abs_mul, abs_mul]
          apply add_le_add
          · exact mul_le_mul hnew (derivative_bound hg _ hx) (abs_nonneg _) (by positivity)
          · exact mul_le_mul ((ConformalPressure.derivative_le_lip (hf i).2.1 hz).trans (hf i).2.2.2.1.le)
              (hdw.trans (min_le_right _ _)) (abs_nonneg _) zero_le_one
        _ ≤ _ := by linarith

/-- Points separated by 4r, in sufficient number to support a v-dimensional
separated subsystem whose lower contraction ratios are c r. -/
private theorem separated_points {K : Set ℝ} {v : ℝ≥0} (hvK : (v : ℝ≥0∞) < dimH K)
    {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c*r < 1 ∧ ∃ F : Finset ℝ, (F : Set ℝ) ⊆ K ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 4*r < |x-y|) ∧ 1 < F.card * (c*r)^(v : ℝ) := by
  obtain ⟨s,hvs,hsK⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hvK
  have hv' : (v : ℝ) < s := by exact_mod_cast ENNReal.coe_lt_coe.mp hvs
  by_contra! hn
  have hU : UpperBoxDimLE K (s : ℝ) := by
    have hr₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have hr₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < min 4 (4/c) :=
      (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    have hr₂ : ∀ᶠ x : ℝ in 𝓝[>] 0, (c/4)^(-(v : ℝ)) ≤ x^((v : ℝ)-s) :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith)).eventually_ge_atTop _
    filter_upwards [hr₀,hr₁,hr₂] with R hR hmax hbound
    have hr : 0 < R/4 := by positivity
    have hh₁ : R/4 < 1 := by linarith [hmax.trans_le (min_le_left _ _)]
    have hh₂ : c*(R/4) < 1 := by
      have H := (lt_div_iff₀ hc).mp (hmax.trans_le (min_le_right _ _)); linarith
    have hscale : (c*(R/4))^(-(v : ℝ)) ≤ R^(-(s : ℝ)) := by
      rw [show c*(R/4)=c/4*R by ring,Real.mul_rpow (by positivity) hR.le]
      calc _ ≤ R^((v:ℝ)-s) * R^(-(v:ℝ)) := by gcongr
           _ = _ := by rw [← Real.rpow_add hR]; ring_nf
    have hn' := Implicit.externalCoveringNumber_le_of_forall_card_le (A := K) (ε := R.toNNReal)
      (n := ⌊R^(-(s:ℝ))⌋₊) (by
        intro F hF hsep
        apply Nat.le_floor
        have H := hn (R/4) hr hh₁ hh₂ F hF (fun x hx y hy hxy => by
          have h := hsep hx hy hxy
          change (R.toNNReal : ℝ≥0∞) < edist x y at h
          rw [edist_dist,Real.dist_eq] at h
          have h' : R < |x-y| := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mp h
          linarith)
        apply le_trans _ hscale
        rw [Real.rpow_neg (by positivity), ← one_div]
        exact (le_div_iff₀ (by positivity)).mpr H)
    calc (Metric.externalCoveringNumber R.toNNReal K : ℝ≥0∞) ≤ (⌊R^(-(s:ℝ))⌋₊ : ℕ) :=
          ENat.toENNReal_le.mpr hn'
       _ ≤ _ := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  have hdim := (dimH_le_lowerBoxDim K).trans ((lowerBoxDim_le_upperBoxDim K).trans
    (iInf₂_le s hU : upperBoxDim K ≤ (s : ℝ≥0∞)))
  exact hsK.not_ge hdim

/-- A strict dimension lower bound persists throughout a C¹ neighbourhood of a
regular interval system. This is the lower semicontinuity used in the final induction. -/
theorem lower_bound_persists [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) {K : Set ℝ} (hK : IsAttractor f K)
    {v : ℝ≥0} (hv : 0 < v) (hKdim : (v : ℝ≥0∞) < dimH K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch α (g i)) →
      Stages.Within g f δ → ∀ K' : Set ℝ, IsAttractor g K' → (v : ℝ≥0∞) ≤ dimH K' := by
  classical
  obtain ⟨c,hc,hcyl⟩ := IntervalGeometry.small_cylinders hα hf hK
  obtain ⟨r,hr,hr₁,hρ₁,F,hFK,hsep,hcard⟩ := separated_points hKdim (half_pos hc)
  have hF : F.Nonempty := by
    by_contra! H
    norm_num [H] at hcard
  let : Nonempty F := ⟨⟨hF.choose,hF.choose_spec⟩⟩
  let ρ := c/2*r
  have hρ : 0 < ρ := mul_pos (half_pos hc) hr
  choose w hmaps hexp using fun i : F => hcyl i (hFK i.2) r hr hr₁
  let e := min (r/2) ρ
  choose d hd hclose using fun i : F => word_continuous hf (w i) (lt_min (half_pos hr) hρ)
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  obtain ⟨j,_,heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  refine ⟨δ, by rw [show δ = d j from heq]; exact hd _, ?_⟩
  intro g hg hgf K' hK'
  have H (i : F) (x : ℝ) (hx : x ∈ I) := hclose i g hg
    (show Stages.Within g f (d i) from fun j z hz => ⟨(hgf j z hz).1.trans
      (Finset.inf'_le d (Finset.mem_univ i)), (hgf j z hz).2.trans
      (Finset.inf'_le d (Finset.mem_univ i))⟩) x hx
  have hball (i : F) (x : ℝ) (hx : x ∈ I) : dist (wordMap g (w i) x) (i : ℝ) ≤ r/2 + r := by
    apply (dist_triangle _ (wordMap f (w i) x) _).trans
    exact add_le_add (by simpa [Real.dist_eq] using (H i x hx).1.trans (min_le_left _ _)) (hmaps i hx)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  apply Implicit.hausdorffMeasure_ne_zero (ι := F) hK'.isCompact hK'.nonempty
    (g := fun i => wordMap g (w i)) (ρ := ρ) (η := r) hρ hρ₁ hr hv
    (by simpa [ρ] using hcard.le) (fun i _ hx => hK'.wordMap_mem (w i) hx)
  · intro i y hy z hz
    have hcy := IntervalGeometry.word_contDiffOn hg (w i)
    have hcf := IntervalGeometry.word_contDiffOn hf (w i)
    let A := wordMap g (w i)
    let B := wordMap f (w i)
    obtain ⟨p,hp,he⟩ := IntervalGeometry.secant (hcy.sub hcf) (hK'.subset_I hy) (hK'.subset_I hz)
    have hdiff (p : ℝ) (hp : p ∈ I) :
        derivWithin (A-B) I p = derivWithin A I p - derivWithin B I p :=
      derivWithin_sub (hcy.differentiableOn one_ne_zero _ hp) (hcf.differentiableOn one_ne_zero _ hp)
    have hdx : |(A y - B y) - (A z - B z)| ≤ ρ * |y-z| := by
      change |(A-B) y - (A-B) z| ≤ _
      change |(A-B) y - (A-B) z| = |derivWithin (A-B) I p| * |y-z| at he
      rw [he, hdiff _ hp]
      exact mul_le_mul_of_nonneg_right ((H i p hp).2.trans (min_le_right _ _)) (abs_nonneg _)
    have hold := hexp i y (hK'.subset_I hy) z (hK'.subset_I hz)
    change c*r*|y-z| ≤ |B y-B z| at hold
    have ht : |B y-B z| ≤ |A y-A z| + ρ*|y-z| := by
      calc |B y-B z| = |(A y-A z)-((A y-B y)-(A z-B z))| := by congr 1; ring
           _ ≤ |A y-A z| + |(A y-B y)-(A z-B z)| := abs_sub _ _
           _ ≤ _ := add_le_add_right hdx _
    change ρ*|y-z| ≤ |A y-A z|
    dsimp [ρ] at ht ⊢; linarith
  · intro i j hij y hy z hz
    have hi := hball i y (hK'.subset_I hy)
    have hj := hball j z (hK'.subset_I hz)
    have h := hsep i i.2 j j.2 (fun he => hij (Subtype.ext he))
    rw [← Real.dist_eq] at h ⊢
    have H₁ := dist_triangle (i : ℝ) (wordMap g (w i) y) (j : ℝ)
    have H₂ := dist_triangle (wordMap g (w i) y) (wordMap g (w j) z) (j : ℝ)
    rw [dist_comm (wordMap g (w i) y)] at hi
    linarith

end SmoothDimensionDrop.DimensionStability
