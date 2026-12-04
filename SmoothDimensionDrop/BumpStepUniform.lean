module

public import SmoothDimensionDrop.BumpDefs
public import SmoothDimensionDrop.BumpStepWords
public import SmoothDimensionDrop.StrongSeparation

@[expose] public section

/-!
# The threshold of the bump construction

Uniform properties of all admissible perturbations below a threshold `δs`: the copies
`f_v + b_j` are regular branches, the extended system consists of injective `c'`-contractions
of `I`, and distinct original branches never agree after words of the extended system applied
to points of `K'`.
-/

namespace SmoothDimensionDrop.BumpStepUniform

open Set IntervalGeometry BumpStepWords Bumps
open scoped ContDiff

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- The copy `f_v + β` is `c'`-Lipschitz on `I` if `c^{|v|} + δs ≤ c'` and `|β'| ≤ δs`. -/
theorem copy_upper (hf : ∀ i, RegularBranch α (f i)) {c δs c' : ℝ}
    (hLip : ∀ i, intervalLip (f i) ≤ c) {v : List ι} (hδ : c ^ v.length + δs ≤ c')
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβd : ∀ x, |deriv β x| ≤ δs) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) :
    |(wordMap f v x + β x) - (wordMap f v y + β y)| ≤ c' * |x - y| := by
  have h1 := word_distance hf hLip v hx hy
  have h2 : |β x - β y| ≤ δs * |x - y| := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hβ.differentiable (by simp) z) (fun z _ => hβd z) (mem_univ y) (mem_univ x)
  rw [add_sub_add_comm]
  nlinarith [abs_add_le (wordMap f v x - wordMap f v y) (β x - β y),
    mul_le_mul_of_nonneg_right hδ (abs_nonneg (x - y))]

/-- The uniform data of the construction: the threshold `δs` and the contraction bound `c' < 1`
of all admissible systems. -/
structure Setup (α : ℝ) (f : ι → ℝ → ℝ) (v : List ι) (K' : Set ℝ) (m : ℕ) (δs c' : ℝ) :
    Prop where
  pos : 0 < δs
  KI : K' ⊆ I
  regular : ∀ b : Fin m → ℝ → ℝ, Adm δs b → ∀ j,
    RegularBranch α (fun x => wordMap f v x + b j x)
  nice : ∀ b : Fin m → ℝ → ℝ, Adm δs b → NiceSys (ext f v b) c'
  sep : ∀ b : Fin m → ℝ → ℝ, Adm δs b → ∀ i i', i ≠ i' → ∀ u w : List (ι ⊕ Fin m), ∀ x ∈ K',
    f i (wordMap (ext f v b) u x) ≠ f i' (wordMap (ext f v b) w x)

/-- The threshold and its uniform data exist. -/
theorem exists_setup [Fintype ι] [Nonempty ι] (hα : 0 < α) (hα₁ : α ≤ 1)
    (hf : ∀ i, RegularBranch α (f i)) {K' : Set ℝ} (hK : IsAttractor f K')
    (hsep : StrongSeparation f K') {v : List ι} (hv : v ≠ []) (m : ℕ) :
    ∃ δs c', Setup α f v K' m δs c' := by
  obtain ⟨a, c, ha, hc0, hc1, hLip, hlow⟩ := generator_bounds fun i => (hf i).c1Branch
  obtain ⟨CH, hCH, hW⟩ := word_derivWithin_holder hα hf
  obtain ⟨η, hη, hηsep⟩ := StrongSep.separation_constant hf hK hsep
  have hcn : c ^ v.length ≤ c := pow_le_of_le_one hc0 hc1.le (List.length_pos_iff.2 hv).ne'
  set ρ := η / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  set c' := (1 + c) / 2 with hc'
  set δs := min (a ^ v.length / 2) (min ((1 - c) / 2) ((1 - c) * ρ))
  have hδ1 : δs < a ^ v.length := (min_le_left _ _).trans_lt (half_lt_self (pow_pos ha _))
  have hδ2 : δs ≤ (1 - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δs ≤ (1 - c) * ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hδpos : 0 < δs :=
    lt_min (by positivity) (lt_min (by linarith) (mul_pos (by linarith) hρ0))
  have hδ' : c ^ v.length + δs ≤ c' := by linarith
  have hc'1 : c' < 1 := by linarith
  have fup (i : ι) : ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ c * |x - y| := fun x hx y hy =>
    (lip_bound (hf i).2.1 hx hy).trans (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))
  have freg (b : Fin m → ℝ → ℝ) (hb : Adm δs b) (j : Fin m) :
      RegularBranch α (fun x => wordMap f v x + b j x) := by
    obtain ⟨hβ, hβ0, -, hβd⟩ := hb j
    have hβdiff : Differentiable ℝ (b j) := hβ.differentiable (by simp)
    have hcd : ContDiffOn ℝ 1 (fun x => wordMap f v x + b j x) I :=
      (word_contDiffOn hf v).add (hβ.of_le (by simp)).contDiffOn
    have hder (x : ℝ) (hx : x ∈ I) : derivWithin (fun x => wordMap f v x + b j x) I x =
        derivWithin (wordMap f v) I x + derivWithin (b j) I x :=
      derivWithin_fun_add ((word_contDiffOn hf v).differentiableOn one_ne_zero x hx)
        (hβdiff x).differentiableWithinAt
    have hne (x : ℝ) (hx : x ∈ I) : derivWithin (fun x => wordMap f v x + b j x) I x ≠ 0 := by
      rw [hder x hx, (hβdiff x).derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)]
      intro h0
      have h1 := word_derivative_lower hf ha.le hlow v hx
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at h1
      linarith [hβd x]
    have he (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) (hxI : x ∈ I) : wordMap f v x + b j x ∈ I := by
      rw [hβ0 x hx, add_zero]
      exact word_mapsTo hf v hxI
    obtain ⟨L, hL0, hL⟩ := exists_derivWithin_lipschitz hβ
    refine ⟨?_, hcd, hne, lt_of_le_of_lt ?_ hc'1, _ + L,
      add_nonneg (mul_nonneg (intervalLip_nonneg (wordMap f v)) hCH) hL0, fun x hx y hy => ?_⟩
    · have h0 := he 0 (fun h => lt_irrefl _ h.1) ⟨le_rfl, zero_le_one⟩
      have h1 := he 1 (fun h => lt_irrefl _ h.2) ⟨zero_le_one, le_rfl⟩
      rcases hcd.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one (injOn_of_deriv hcd hne)
        with hm | hm
      · exact hm.monotoneOn.mapsTo_Icc.mono_right (Icc_subset_Icc h0.1 h1.2)
      · exact hm.antitoneOn.mapsTo_Icc.mono_right (Icc_subset_Icc h1.1 h0.2)
    · exact intervalLip_le fun x hx y hy => copy_upper hf hLip hδ' hβ hβd hx hy
    · have hd : |x - y| ≤ 1 := Real.dist_le_of_mem_Icc_01 hx hy
      rw [hder x hx, hder y hy, add_sub_add_comm, add_mul]
      exact (abs_add_le _ _).trans (add_le_add ((hW v x hx y hy).trans_eq (mul_assoc _ _ _).symm)
        ((hL x hx y hy).trans (mul_le_mul_of_nonneg_left
          (Real.self_le_rpow_of_le_one (abs_nonneg _) hd hα₁) hL0)))
  have fρ (i : ι) {x k : ℝ} (hx : x ∈ I) (hk : k ∈ K') (hxk : |x - k| ≤ ρ) :
      |f i x - f i k| ≤ ρ := by
    nlinarith [fup i x hx k (hK.subset_I hk), abs_nonneg (x - k)]
  set V := {x | x ∈ I ∧ ∃ k ∈ K', |x - k| ≤ ρ}
  have mapsV (b : Fin m → ℝ → ℝ) (hb : Adm δs b) : ∀ i, MapsTo (ext f v b i) V V := by
    rintro (i | j) x ⟨hxI, k, hk, hxk⟩
    · exact ⟨(hf i).1 hxI, f i k, by simpa using hK.wordMap_mem [i] hk, fρ i hxI hk hxk⟩
    · refine ⟨(freg b hb j).1 hxI, wordMap f v k, hK.wordMap_mem v hk, ?_⟩
      have h1 := word_distance hf hLip v hxI (hK.subset_I hk)
      have h2 := abs_add_le (wordMap f v x - wordMap f v k) (b j x)
      rw [sub_add_eq_add_sub] at h2
      show |wordMap f v x + b j x - wordMap f v k| ≤ ρ
      nlinarith [(hb j).2.2.1 x, mul_le_mul hcn hxk (abs_nonneg _) hc0]
  refine ⟨δs, c', hδpos, hK.subset_I, freg, fun b hb => ?_, fun b hb i i' hii u w x hx he => ?_⟩
  · have hreg : ∀ i, RegularBranch α (ext f v b i) := Sum.rec hf (freg b hb)
    refine ⟨by linarith, hc'1, fun i => (hreg i).1,
      fun i => injOn_of_deriv (hreg i).2.1 (hreg i).2.2.1, ?_⟩
    rintro (i | j) x hx y hy
    · exact (fup i x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · exact copy_upper hf hLip hδ' (hb j).1 (hb j).2.2.2 hx hy
  · have hxV : x ∈ V := ⟨hK.subset_I hx, x, hx, by simp [hρ0.le]⟩
    obtain ⟨hpI, k, hk, hpk⟩ := mapsTo_wordMap (mapsV b hb) u hxV
    obtain ⟨hqI, k', hk', hqk⟩ := mapsTo_wordMap (mapsV b hb) w hxV
    have h1 := fρ i hpI hk hpk
    have h2 := fρ i' hqI hk' hqk
    have h3 := hηsep i i' hii k hk k' hk'
    have h4 := abs_sub_le (f i k) (f i' (wordMap (ext f v b) w x)) (f i' k')
    rw [he, abs_sub_comm] at h1
    linarith

end SmoothDimensionDrop.BumpStepUniform
