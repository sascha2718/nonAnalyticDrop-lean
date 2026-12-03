module

public import SmoothDimensionDrop.ConformalPressure

@[expose] public section

/-!
# Uniform and Hölder bounds for interval derivatives

Both the uniform derivative bound and the Hölder seminorm are kept explicit,
so the estimates can be applied to perturbations tending to a constant map.
-/

namespace SmoothDimensionDrop.CoordinateTransport

open Set
open IntervalGeometry

/-- Uniform and Hölder bounds for the derivative within the closed interval. -/
structure DerivativeBounds (α : ℝ) (g : ℝ → ℝ) (B L : ℝ) : Prop where
  contDiff : ContDiffOn ℝ 1 g I
  nonneg_bound : 0 ≤ B
  nonneg_holder : 0 ≤ L
  bound : ∀ x ∈ I, |derivWithin g I x| ≤ B
  holder : ∀ x ∈ I, ∀ y ∈ I,
    |derivWithin g I x - derivWithin g I y| ≤ L * |x-y| ^ α

private theorem zero_I : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
private theorem one_I : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

theorem DerivativeBounds.weaken {α B L B' L' : ℝ} {g : ℝ → ℝ}
    (h : DerivativeBounds α g B L) (hb : B ≤ B') (hl : L ≤ L') :
    DerivativeBounds α g B' L' :=
  ⟨h.contDiff,h.nonneg_bound.trans hb,h.nonneg_holder.trans hl,
    fun x hx => (h.bound x hx).trans hb, fun x hx y hy =>
    (h.holder x hx y hy).trans (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem DerivativeBounds.distance {α B L : ℝ} {g : ℝ → ℝ}
    (h : DerivativeBounds α g B L) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |g x - g y| ≤ B * |x-y| := by
  obtain ⟨z,hz,he⟩ := secant h.contDiff hx hy
  exact he.trans_le (mul_le_mul_of_nonneg_right (h.bound _ hz) (abs_nonneg _))

theorem DerivativeBounds.lip_le {α B L : ℝ} {g : ℝ → ℝ} (h : DerivativeBounds α g B L) :
    intervalLip g ≤ B := by
  apply csSup_le
  · exact ⟨_,0,zero_I,1,one_I,zero_ne_one,rfl⟩
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h.distance hx hy)

/-- A multiplicative distortion estimate gives an additive one scaled by the
larger derivative. -/
theorem sub_le_of_exp_ratio {a b v B : ℝ} (ha : 0 ≤ a) (hB : a ≤ B) (hv : 0 ≤ v)
    (h : a ≤ Real.exp v * b) : a-b ≤ B*v := by
  have h₁ := mul_le_mul_of_nonneg_left h (Real.exp_pos (-v)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) ha
  nlinarith [mul_le_mul_of_nonneg_right hB hv]

private theorem abs_difference_of_nonzero {u : ℝ → ℝ} (hu : ContinuousOn u I)
    (hn : ∀ x ∈ I, u x ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |u x-u y| = abs (|u x| - |u y|) := by
  have exclude {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hn' : u a < 0) (hp : 0 < u b) : False := by
    obtain ⟨z,hz,hzero⟩ := isPreconnected_Icc.intermediate_value ha hb hu
      (show 0 ∈ Icc (u a) (u b) from ⟨hn'.le,hp.le⟩)
    exact hn z hz hzero
  rcases lt_or_gt_of_ne (hn x hx) with hx' | hx' <;> rcases lt_or_gt_of_ne (hn y hy) with hy' | hy'
  · rw [abs_of_neg hx',abs_of_neg hy',neg_sub_neg,abs_sub_comm]
  · exact (exclude hx hy hx' hy').elim
  · exact (exclude hy hx hy' hx').elim
  · rw [abs_of_pos hx',abs_of_pos hy']

/-- All words have derivative and Hölder seminorm exponentially small in the
word length. Either orientation is allowed. -/
theorem small_original_words {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ}
    {f : ι → ℝ → ℝ} (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) :
    ∃ b A : ℝ, 0 ≤ b ∧ b < 1 ∧ 0 ≤ A ∧ ∀ w : List ι,
      DerivativeBounds α (wordMap f w) (b^w.length) (A*b^w.length) := by
  obtain ⟨_,b,_,_,hb,hb1,_,hLip,_,_⟩ := generator_bounds hf
  obtain ⟨A,hA,hratio⟩ := word_distortion_modulus hα hf
  have hn (w : List ι) {x} (hx : x ∈ I) : derivWithin (wordMap f w) I x ≠ 0 := by
    induction w with
    | nil => rw [wordMap_nil,derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]; exact one_ne_zero
    | cons i w ih => rw [word_derivative hf i w hx]; exact mul_ne_zero ((hf i).2.2.1 _ (word_mapsTo hf w hx)) ih
  have hbnd (w : List ι) {x} (hx : x ∈ I) : |derivWithin (wordMap f w) I x| ≤ b ^ w.length := by
    induction w with
    | nil => simp [derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
    | cons i w ih =>
      rw [word_derivative hf i w hx,abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul ((ConformalPressure.derivative_le_lip (hf i).2.1 (word_mapsTo hf w hx)).trans (hLip i))
        ih (abs_nonneg _) hb
  refine ⟨b,A,hb,hb1,hA,fun w => ⟨word_contDiffOn hf w,pow_nonneg hb _,mul_nonneg hA (pow_nonneg hb _),
    fun _ hx => hbnd w hx,?_⟩⟩
  intro x hx y hy
  have hdir {z p : ℝ} (hz : z ∈ I) (hp : p ∈ I) :
      |derivWithin (wordMap f w) I z| - |derivWithin (wordMap f w) I p| ≤
        b^w.length * (A * |z-p|^α) :=
    sub_le_of_exp_ratio (abs_nonneg _) (hbnd w hz) (mul_nonneg hA (Real.rpow_nonneg (abs_nonneg _) _))
      (hratio w z hz p hp)
  rw [abs_difference_of_nonzero ((word_contDiffOn hf w).continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl) (fun _ hz => hn w hz) hx hy]
  have h₁ := hdir hx hy
  have h₂ := hdir hy hx
  rw [abs_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem DerivativeBounds.regular {α B L : ℝ} {g : ℝ → ℝ} (h : DerivativeBounds α g B L)
    (hm : MapsTo g I I) (hn : ∀ x ∈ I, derivWithin g I x ≠ 0) (hb : B < 1) :
    RegularBranch α g :=
  ⟨hm,h.contDiff,hn,h.lip_le.trans_lt hb,L,h.nonneg_holder,h.holder⟩

end SmoothDimensionDrop.CoordinateTransport
