module

public import SmoothDimensionDrop.BumpStepWords
public import SmoothDimensionDrop.CoordinateTransport

@[expose] public section

/-!
# The threshold of the bump construction

Uniform properties of all admissible perturbations below a threshold `δs`: the copies
`f_v + b_j` are regular branches, and the extended system consists of injective
contractions of `I` that preserve a closed neighbourhood `V` of `K'` on which the original
branches have pairwise disjoint images.
-/

namespace SmoothDimensionDrop.BumpStepUniform

open Set Filter Topology IntervalGeometry BumpStepWords Bumps
open scoped ContDiff

variable {ι : Type*}

/-- Admissibility is monotone in the threshold. -/
theorem adm_mono {m : ℕ} {δ δ' : ℝ} {b : Fin m → ℝ → ℝ} (hb : Adm δ b) (h : δ ≤ δ') :
    Adm δ' b :=
  fun j => ⟨(hb j).1, (hb j).2.1, fun x => ((hb j).2.2.1 x).trans h,
    fun x => ((hb j).2.2.2 x).trans h⟩

/-- A secant bound on `I` bounds the interval Lipschitz constant. -/
theorem intervalLip_le_of {g : ℝ → ℝ} {L : ℝ} (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|) :
    intervalLip g ≤ L := by
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h _ hx _ hy)

/-- A smooth function has an `α`-Hölder derivative on `I` for `α ≤ 1`. -/
theorem holder_of_contDiff {α : ℝ} (hα : α ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin g I x - derivWithin g I y| ≤ H * |x - y| ^ α := by
  have hc : ContDiffOn ℝ 1 (derivWithin g I) I :=
    hg.contDiffOn.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨L, L.coe_nonneg, fun x hx y hy => ?_⟩
  have hd : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  have he : |x - y| ≤ |x - y| ^ α := by
    by_cases hz : x = y
    · subst y; simp [Real.zero_rpow_nonneg]
    · simpa using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hz)) hd hα
  exact (show |derivWithin g I x - derivWithin g I y| ≤ L * |x - y| by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_left he L.coe_nonneg)

/-- A lower secant bound with a positive constant gives injectivity on `I`. -/
theorem injOn_of_lower {g : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ x ∈ I, ∀ y ∈ I, κ * |x - y| ≤ |g x - g y|) : InjOn g I := by
  intro x hx y hy hxy
  have h1 := h x hx y hy
  rw [hxy, sub_self, abs_zero] at h1
  have h2 : |x - y| ≤ 0 := by nlinarith [abs_nonneg (x - y)]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- An upper secant bound gives continuity on `I`. -/
theorem continuousOn_of_upper {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|) : ContinuousOn g I := by
  have hg : LipschitzOnWith (Real.toNNReal L) g I :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa [Real.dist_eq, Real.coe_toNNReal _ hL] using h x hx y hy
  exact hg.continuousOn

/-- A map with two-sided secant bounds on `I`, `0 < κ`, sending the endpoints into `I`, is a
letter of a `NiceSys`. -/
theorem letter_of {g : ℝ → ℝ} {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hlow : ∀ x ∈ I, ∀ y ∈ I, κ * |x - y| ≤ |g x - g y|)
    (hup : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ L * |x - y|) (h0 : g 0 ∈ I) (h1 : g 1 ∈ I) :
    MapsTo g I I ∧ MapsTo g (Ioo 0 1) (Ioo 0 1) ∧ InjOn g I :=
  have hi := injOn_of_lower hκ hlow
  ⟨(mapsTo_of_injOn (continuousOn_of_upper hL hup) hi h0 h1).1,
    (mapsTo_of_injOn (continuousOn_of_upper hL hup) hi h0 h1).2, hi⟩

variable {α : ℝ} {f : ι → ℝ → ℝ}

/-- The chain rule lower bound `a^{|w|} ≤ |f_w'|` on `I`. -/
theorem word_deriv_lower (hf : ∀ i, RegularBranch α (f i)) {a : ℝ} (ha : 0 ≤ a)
    (hlow : ∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|) (w : List ι) {x : ℝ} (hx : x ∈ I) :
    a ^ w.length ≤ |derivWithin (wordMap f w) I x| := by
  induction w with
  | nil => simp [derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
  | cons i w ih =>
    rw [word_derivative hf i w hx, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hlow i _ (word_mapsTo hf w hx)) ih (pow_nonneg ha _) (abs_nonneg _)

/-- The lower secant bound `a^{|w|} |x - y| ≤ |f_w x - f_w y|` on `I`. -/
theorem word_lower (hf : ∀ i, RegularBranch α (f i)) {a : ℝ} (ha : 0 ≤ a)
    (hlow : ∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|) (w : List ι) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : a ^ w.length * |x - y| ≤ |wordMap f w x - wordMap f w y| := by
  obtain ⟨z, hz, he⟩ := secant (word_contDiffOn hf w) hx hy
  rw [he]
  exact mul_le_mul_of_nonneg_right (word_deriv_lower hf ha hlow w hz) (abs_nonneg _)

section Copy

variable {a c δs c' : ℝ} {v : List ι} {β : ℝ → ℝ}

/-- A function with derivative bounded by `δs` is `δs`-Lipschitz. -/
theorem pert_sub_le (hβ : ContDiff ℝ ∞ β) (hβd : ∀ x, |deriv β x| ≤ δs) (x y : ℝ) :
    |β x - β y| ≤ δs * |x - y| := by
  obtain ⟨ξ, hξ⟩ := Words.exists_sub_eq_deriv_mul (hβ.differentiable (by simp)) x y
  rw [hξ, abs_mul]
  exact mul_le_mul_of_nonneg_right (hβd ξ) (abs_nonneg _)

theorem copy_lower (hf : ∀ i, RegularBranch α (f i)) (ha : 0 < a)
    (hlow : ∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|) (hδ : δs ≤ a ^ v.length / 2)
    (hβ : ContDiff ℝ ∞ β) (hβd : ∀ x, |deriv β x| ≤ δs) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    a ^ v.length / 2 * |x - y| ≤ |(wordMap f v x + β x) - (wordMap f v y + β y)| := by
  have h1 := word_lower hf ha.le hlow v hx hy
  have h2 := pert_sub_le hβ hβd x y
  have h3 : δs * |x - y| ≤ a ^ v.length / 2 * |x - y| :=
    mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have h4 : |wordMap f v x - wordMap f v y| - |β x - β y| ≤
      |(wordMap f v x + β x) - (wordMap f v y + β y)| := by
    have := abs_sub_abs_le_abs_sub (wordMap f v x - wordMap f v y) (-(β x - β y))
    rw [abs_neg] at this
    convert this using 2; ring
  linarith

theorem copy_upper (hf : ∀ i, RegularBranch α (f i)) (hc : 0 ≤ c)
    (hLip : ∀ i, intervalLip (f i) ≤ c) (hδ : c ^ v.length + δs ≤ c')
    (hβ : ContDiff ℝ ∞ β) (hβd : ∀ x, |deriv β x| ≤ δs) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |(wordMap f v x + β x) - (wordMap f v y + β y)| ≤ c' * |x - y| := by
  have h1 := word_distance hf hc hLip v hx hy
  have h2 := pert_sub_le hβ hβd x y
  have h3 : |(wordMap f v x + β x) - (wordMap f v y + β y)| ≤
      |wordMap f v x - wordMap f v y| + |β x - β y| := by
    rw [show (wordMap f v x + β x) - (wordMap f v y + β y) =
      (wordMap f v x - wordMap f v y) + (β x - β y) by ring]
    exact abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_right hδ (abs_nonneg (x - y))]

theorem copy_endpoints (hf : ∀ i, RegularBranch α (f i)) (hβ0 : ∀ x, x ∉ Ioo (0 : ℝ) 1 → β x = 0) :
    wordMap f v 0 + β 0 ∈ I ∧ wordMap f v 1 + β 1 ∈ I := by
  rw [hβ0 0 (fun h => lt_irrefl _ h.1), hβ0 1 (fun h => lt_irrefl _ h.2), add_zero, add_zero]
  exact ⟨word_mapsTo hf v ⟨le_rfl, zero_le_one⟩, word_mapsTo hf v ⟨zero_le_one, le_rfl⟩⟩

/-- The copy `f_v + β` of a small smooth perturbation `β` vanishing at the endpoints is a
regular branch. -/
theorem copy_regular (hα₁ : α ≤ 1) (hf : ∀ i, RegularBranch α (f i)) (ha : 0 < a) (hc : 0 ≤ c)
    (hLip : ∀ i, intervalLip (f i) ≤ c) (hlow : ∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|)
    (hδ : δs ≤ a ^ v.length / 2) (hδ' : c ^ v.length + δs ≤ c') (hc' : c' < 1)
    {Hv : ℝ} (hHv : 0 ≤ Hv) (hHolder : ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f v) I x - derivWithin (wordMap f v) I y| ≤ Hv * |x - y| ^ α)
    (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ x, x ∉ Ioo (0 : ℝ) 1 → β x = 0)
    (hβd : ∀ x, |deriv β x| ≤ δs) :
    RegularBranch α (fun x => wordMap f v x + β x) := by
  have hβdiff : Differentiable ℝ β := hβ.differentiable (by simp)
  have hpos : 0 < a ^ v.length / 2 := by positivity
  have hc'0 : 0 ≤ c' := by
    have h0 : 0 ≤ δs := (abs_nonneg _).trans (hβd 0)
    have : 0 ≤ c ^ v.length := pow_nonneg hc _
    linarith
  have hlowg := fun x (hx : x ∈ I) y (hy : y ∈ I) => copy_lower hf ha hlow hδ hβ hβd hx hy
  have hupg := fun x (hx : x ∈ I) y (hy : y ∈ I) => copy_upper hf hc hLip hδ' hβ hβd hx hy
  obtain ⟨he0, he1⟩ := copy_endpoints (v := v) hf hβ0
  have hder (x : ℝ) (hx : x ∈ I) : derivWithin (fun x => wordMap f v x + β x) I x =
      derivWithin (wordMap f v) I x + deriv β x := by
    rw [derivWithin_fun_add ((word_contDiffOn hf v).differentiableOn one_ne_zero x hx)
      (hβdiff x).differentiableWithinAt,
      (hβdiff x).derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)]
  obtain ⟨Hb, hHb, hHolderb⟩ := holder_of_contDiff hα₁ hβ
  refine ⟨(letter_of hpos hc'0 hlowg hupg he0 he1).1,
    (word_contDiffOn hf v).add (hβ.of_le (by simp)).contDiffOn, ?_,
    (intervalLip_le_of hupg).trans_lt hc', Hv + Hb, add_nonneg hHv hHb, ?_⟩
  · intro x hx
    rw [hder x hx]
    have h1 := word_deriv_lower hf ha.le hlow v hx
    have h2 := hβd x
    intro h0
    have : |derivWithin (wordMap f v) I x| ≤ δs := by
      rw [show derivWithin (wordMap f v) I x = -deriv β x by linarith, abs_neg]; exact h2
    linarith
  · intro x hx y hy
    have hder' (z : ℝ) (hz : z ∈ I) : derivWithin (fun x => wordMap f v x + β x) I z =
        derivWithin (wordMap f v) I z + derivWithin β I z := by
      rw [hder z hz, (hβdiff z).derivWithin ((uniqueDiffOn_Icc zero_lt_one) z hz)]
    rw [hder' x hx, hder' y hy]
    calc |(derivWithin (wordMap f v) I x + derivWithin β I x) -
          (derivWithin (wordMap f v) I y + derivWithin β I y)|
        ≤ |derivWithin (wordMap f v) I x - derivWithin (wordMap f v) I y| +
            |derivWithin β I x - derivWithin β I y| := by
          rw [show (derivWithin (wordMap f v) I x + derivWithin β I x) -
            (derivWithin (wordMap f v) I y + derivWithin β I y) =
            (derivWithin (wordMap f v) I x - derivWithin (wordMap f v) I y) +
            (derivWithin β I x - derivWithin β I y) by ring]
          exact abs_add_le _ _
      _ ≤ Hv * |x - y| ^ α + Hb * |x - y| ^ α :=
          add_le_add (hHolder x hx y hy) (hHolderb x hx y hy)
      _ = (Hv + Hb) * |x - y| ^ α := by ring

end Copy

@[simp] theorem ext_inl (f : ι → ℝ → ℝ) (v : List ι) {m : ℕ} (b : Fin m → ℝ → ℝ) (i : ι) :
    ext f v b (Sum.inl i) = f i := rfl

@[simp] theorem ext_inr (f : ι → ℝ → ℝ) (v : List ι) {m : ℕ} (b : Fin m → ℝ → ℝ) (j : Fin m) :
    ext f v b (Sum.inr j) = fun x => wordMap f v x + b j x := rfl

/-- The uniform data of the construction: the threshold `δs`, the contraction bound `c' < 1` of all admissible
systems and the closed neighbourhood `V` of `K'`. -/
structure Setup (α : ℝ) (f : ι → ℝ → ℝ) (v : List ι) (K' : Set ℝ) (m : ℕ) (δs c' : ℝ)
    (V : Set ℝ) : Prop where
  pos : 0 < δs
  K_sub : K' ⊆ V
  V_sub : V ⊆ I
  regular : ∀ b : Fin m → ℝ → ℝ, Adm δs b → ∀ j,
    RegularBranch α (fun x => wordMap f v x + b j x)
  nice : ∀ b : Fin m → ℝ → ℝ, Adm δs b → NiceSys (ext f v b) c'
  mapsV : ∀ b : Fin m → ℝ → ℝ, Adm δs b → ∀ i, MapsTo (ext f v b i) V V
  disjV : Pairwise fun i i' => Disjoint (f i '' V) (f i' '' V)

/-- Under strong separation, distinct first-level images of `K'` are at a uniform positive
distance. -/
theorem exists_sep_const [Finite ι] (hf : ∀ i, RegularBranch α (f i)) {K' : Set ℝ}
    (hK : IsAttractor f K') (hsep : StrongSeparation f K') :
    ∃ η > 0, ∀ i i', i ≠ i' → ∀ k ∈ K', ∀ k' ∈ K', η ≤ |f i k - f i' k'| := by
  have cpt (i : ι) : IsCompact (f i '' K') :=
    hK.isCompact.image_of_continuousOn ((hf i).2.1.continuousOn.mono hK.subset_I)
  apply exists_pos_of_eventually
  rw [Filter.eventually_all]; intro i
  rw [Filter.eventually_all]; intro i'
  by_cases hii : i = i'
  · exact Eventually.of_forall fun e h => absurd hii h
  · obtain ⟨d, hd, hdist⟩ := exists_pos_le_abs_sub (cpt i) (cpt i') (hsep hii)
    filter_upwards [eventually_lt hd] with e he
    intro _ k hk k' hk'
    exact he.le.trans (hdist _ (mem_image_of_mem _ hk) _ (mem_image_of_mem _ hk'))

/-- The threshold and its uniform data exist. -/
theorem exists_setup [Fintype ι] [Nonempty ι] (hα : 0 < α) (hα₁ : α ≤ 1)
    (hf : ∀ i, RegularBranch α (f i)) {K' : Set ℝ} (hK : IsAttractor f K')
    (hsep : StrongSeparation f K') {v : List ι} (hv : v ≠ []) (m : ℕ) :
    ∃ δs c' V, Setup α f v K' m δs c' V := by
  obtain ⟨a, c, _, ha, hc0, hc1, _, hLip, hlow, _⟩ := generator_bounds hf
  obtain ⟨_, _, _, _, _, hW⟩ := CoordinateTransport.small_original_words hα hf
  obtain ⟨η, hη, hηsep⟩ := exists_sep_const hf hK hsep
  have hHv := (hW v).holder
  have hHvnn := (hW v).nonneg_holder
  have hn : v.length ≠ 0 := (List.length_pos_iff.2 hv).ne'
  have hcn : c ^ v.length ≤ c := pow_le_of_le_one hc0 hc1.le hn
  set ρ := η / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  set c' := (1 + c) / 2 with hc'
  set δs := min (a ^ v.length / 2) (min ((1 - c) / 2) ((1 - c) * ρ)) with hδs
  have hδ1 : δs ≤ a ^ v.length / 2 := min_le_left _ _
  have hδ2 : δs ≤ (1 - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δs ≤ (1 - c) * ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hδpos : 0 < δs :=
    lt_min (by positivity) (lt_min (by linarith) (mul_pos (by linarith) hρ0))
  have hc'0 : 0 ≤ c' := by linarith
  have hc'1 : c' < 1 := by linarith
  have hδ' : c ^ v.length + δs ≤ c' := by linarith
  have hpos : 0 < a ^ v.length / 2 := by positivity
  have flow (i : ι) : ∀ x ∈ I, ∀ y ∈ I, a * |x - y| ≤ |f i x - f i y| := fun x hx y hy => by
    obtain ⟨z, hz, he⟩ := secant (hf i).2.1 hx hy
    rw [he]
    exact mul_le_mul_of_nonneg_right (hlow i z hz) (abs_nonneg _)
  have fup (i : ι) : ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ c * |x - y| := fun x hx y hy =>
    (lip_bound (hf i).2.1 hx hy).trans (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))
  have fup' (i : ι) : ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ c' * |x - y| := fun x hx y hy =>
    (fup i x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have letters (b : Fin m → ℝ → ℝ) (hb : Adm δs b) (i : ι ⊕ Fin m) :
      MapsTo (ext f v b i) I I ∧ MapsTo (ext f v b i) (Ioo 0 1) (Ioo 0 1) ∧
        InjOn (ext f v b i) I ∧
        ∀ x ∈ I, ∀ y ∈ I, |ext f v b i x - ext f v b i y| ≤ c' * |x - y| := by
    cases i with
    | inl i =>
      have h := letter_of ha hc0 (flow i) (fup i) ((hf i).1 hz) ((hf i).1 ho)
      exact ⟨h.1, h.2.1, h.2.2, fup' i⟩
    | inr j =>
      have hlowg := fun x (hx : x ∈ I) y (hy : y ∈ I) =>
        copy_lower hf ha hlow hδ1 (hb j).1 (hb j).2.2.2 hx hy
      have hupg := fun x (hx : x ∈ I) y (hy : y ∈ I) =>
        copy_upper hf hc0 hLip hδ' (hb j).1 (hb j).2.2.2 hx hy
      obtain ⟨he0, he1⟩ := copy_endpoints (v := v) hf (hb j).2.1
      have h := letter_of hpos hc'0 hlowg hupg he0 he1
      exact ⟨h.1, h.2.1, h.2.2, hupg⟩
  refine ⟨δs, c', {x | x ∈ I ∧ ∃ k ∈ K', |x - k| ≤ ρ},
    ⟨hδpos, fun k hk => ⟨hK.subset_I hk, k, hk, by simp [hρ0.le]⟩, fun x hx => hx.1,
      ?_, ?_, ?_, ?_⟩⟩
  · intro b hb j
    exact copy_regular hα₁ hf ha hc0 hLip hlow hδ1 hδ' hc'1 hHvnn hHv (hb j).1 (hb j).2.1
      (hb j).2.2.2
  · intro b hb
    exact ⟨hc'0, hc'1, fun i => (letters b hb i).1, fun i => (letters b hb i).2.1,
      fun i => (letters b hb i).2.2.1, fun i => (letters b hb i).2.2.2⟩
  · intro b hb i x ⟨hxI, k, hk, hxk⟩
    have hkI := hK.subset_I hk
    refine ⟨(letters b hb i).1 hxI, ?_⟩
    have hcρ : c * |x - k| ≤ c * ρ := mul_le_mul_of_nonneg_left hxk hc0
    cases i with
    | inl i =>
      refine ⟨f i k, by simpa using hK.wordMap_mem [i] hk, ?_⟩
      have := fup i x hxI k hkI
      simp only [ext_inl]
      nlinarith
    | inr j =>
      refine ⟨wordMap f v k, hK.wordMap_mem v hk, ?_⟩
      have h1 := word_distance hf hc0 hLip v hxI hkI
      have h2 := (hb j).2.2.1 x
      have h3 : c ^ v.length * |x - k| ≤ c * ρ :=
        (mul_le_mul_of_nonneg_right hcn (abs_nonneg _)).trans hcρ
      simp only [ext_inr]
      calc |wordMap f v x + b j x - wordMap f v k|
          ≤ |wordMap f v x - wordMap f v k| + |b j x| := by
            rw [show wordMap f v x + b j x - wordMap f v k =
              (wordMap f v x - wordMap f v k) + b j x by ring]
            exact abs_add_le _ _
        _ ≤ ρ := by nlinarith
  · intro i i' hii
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxI, k, hk, hxk⟩, rfl⟩ ⟨x', ⟨hxI', k', hk', hxk'⟩, he⟩
    have h1 := hηsep i i' hii k hk k' hk'
    have h2 := fup i x hxI k (hK.subset_I hk)
    have h3 := fup i' x' hxI' k' (hK.subset_I hk')
    have h4 : |f i k - f i' k'| ≤ |f i k - f i x| + |f i' x' - f i' k'| := by
      rw [he]; exact abs_sub_le _ _ _
    rw [abs_sub_comm (f i k) (f i x)] at h4
    have h5 : c * |x - k| ≤ c * ρ := mul_le_mul_of_nonneg_left hxk hc0
    have h6 : c * |x' - k'| ≤ c * ρ := mul_le_mul_of_nonneg_left hxk' hc0
    nlinarith

end SmoothDimensionDrop.BumpStepUniform
