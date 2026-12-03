module

public import SmoothDimensionDrop.BumpStepStab
public import SmoothDimensionDrop.Bump
public import SmoothDimensionDrop.Words
public import SmoothDimensionDrop.Attractor

@[expose] public section

/-!
# Separating two words by one bump

The bump step in its reduced form: the two words are `a_j u'` and `w₁`, where
`w₁` does not begin with `a_j`, and their maps agree on `K'`. A point `x ∈ K' ∩ (0,1)`
avoids finitely many exceptional points, and a bump added to the copy `a_j` near
`y = f_{u'}(x)` separates the two words at `x` without creating short returns of its support.
-/

namespace SmoothDimensionDrop.BumpStepCore

open Set Filter Topology BumpStepWords BumpStepUniform Bumps
open scoped ContDiff

section Generic

variable {κ : Type*} {F : κ → ℝ → ℝ} {c : ℝ}

theorem wordMap_split (s t : List κ) (l : κ) (x : ℝ) :
    wordMap F (s ++ l :: t) x = wordMap F s (F l (wordMap F t x)) := by
  rw [wordMap_append]; rfl

theorem mem_tails_of_eq {u s t : List κ} {l : κ} (h : u = s ++ l :: t) : t ∈ u.tails := by
  rw [List.mem_tails]
  exact ⟨s ++ [l], by simp [h]⟩

/-- Choice of the point `x`: it lies in `K' ∩ (0,1)`, the letter `l` is never applied at
`y = f_{u'}(x)` along the evaluation of `u'` or `w₁`, and no nonempty word shorter than `N`
fixes `y`. -/
theorem exists_good_point [Finite κ] (hn : NiceSys F c) {K' : Set ℝ} (hKI : K' ⊆ I)
    (hinf : K'.Infinite) {l : κ} {u' w₁ : List κ} (hw₁ : ∀ s t, w₁ = s ++ l :: t → s ≠ [])
    (heq : ∀ x ∈ K', wordMap F (l :: u') x = wordMap F w₁ x) (N : ℕ) :
    ∃ x ∈ K', x ∈ Ioo (0 : ℝ) 1 ∧
      (∀ s t, u' = s ++ l :: t → wordMap F t x ≠ wordMap F u' x) ∧
      (∀ s t, w₁ = s ++ l :: t → wordMap F t x ≠ wordMap F u' x) ∧
      ∀ h : List κ, h ≠ [] → h.length < N →
        wordMap F h (wordMap F u' x) ≠ wordMap F u' x := by
  set B₁ := ⋃ t ∈ {t | t ∈ u'.tails},
    {x | x ∈ I ∧ (∃ s, u' = s ++ l :: t) ∧ wordMap F t x = wordMap F u' x}
  set B₂ := ⋃ t ∈ {t | t ∈ w₁.tails},
    {x | x ∈ K' ∧ (∃ s, w₁ = s ++ l :: t) ∧ wordMap F t x = wordMap F u' x}
  set B₃ := ⋃ h ∈ {h : List κ | h.length < N},
    {x | x ∈ I ∧ h ≠ [] ∧ wordMap F h (wordMap F u' x) = wordMap F u' x}
  have hB₁ : B₁.Finite := (List.finite_toSet _).biUnion fun t _ => Set.Subsingleton.finite (by
    rintro x₁ ⟨hx₁, ⟨s, hs⟩, he₁⟩ x₂ ⟨hx₂, -, he₂⟩
    have hfix : ∀ x, wordMap F t x = wordMap F u' x →
        wordMap F (s ++ [l]) (wordMap F t x) = wordMap F t x := fun x hx => by
      rw [wordMap_append]
      calc (wordMap F s ∘ wordMap F [l]) (wordMap F t x) = wordMap F (s ++ l :: t) x := by
            rw [wordMap_split]; rfl
        _ = wordMap F t x := by rw [← hs, hx]
    have hsl : s ++ [l] ≠ [] := by simp
    exact hn.word_injOn t hx₁ hx₂ (hn.word_fixed_unique hsl (hn.word_mapsTo t hx₁)
      (hn.word_mapsTo t hx₂) (hfix x₁ he₁) (hfix x₂ he₂)))
  have hB₂ : B₂.Finite := (List.finite_toSet _).biUnion fun t _ => Set.Subsingleton.finite (by
    rintro x₁ ⟨hx₁, ⟨s, hs⟩, he₁⟩ x₂ ⟨hx₂, -, he₂⟩
    have hfix : ∀ x ∈ K', wordMap F t x = wordMap F u' x →
        wordMap F s (wordMap F w₁ x) = wordMap F w₁ x := fun x hxK hx => by
      calc wordMap F s (wordMap F w₁ x) = wordMap F s (wordMap F (l :: u') x) := by
            rw [heq x hxK]
        _ = wordMap F s (F l (wordMap F t x)) := by rw [hx]; rfl
        _ = wordMap F w₁ x := by rw [hs, wordMap_split]
    have hx₁I := hKI hx₁
    have hx₂I := hKI hx₂
    exact hn.word_injOn w₁ hx₁I hx₂I (hn.word_fixed_unique (hw₁ s t hs)
      (hn.word_mapsTo w₁ hx₁I) (hn.word_mapsTo w₁ hx₂I) (hfix x₁ hx₁ he₁) (hfix x₂ hx₂ he₂)))
  have hB₃ : B₃.Finite := (List.finite_length_lt _ N).biUnion fun h _ =>
    Set.Subsingleton.finite (by
      rintro x₁ ⟨hx₁, hh, he₁⟩ x₂ ⟨hx₂, -, he₂⟩
      exact hn.word_injOn u' hx₁ hx₂ (hn.word_fixed_unique hh (hn.word_mapsTo u' hx₁)
        (hn.word_mapsTo u' hx₂) he₁ he₂))
  have hinf' : (K' ∩ Ioo 0 1).Infinite := by
    refine (hinf.sdiff ((Set.finite_singleton (1 : ℝ)).insert 0)).mono ?_
    rintro x ⟨hxK, hx01⟩
    have hx := hKI hxK
    refine ⟨hxK, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl; exact hx01 (by simp)
    · rintro rfl; exact hx01 (by simp)
  obtain ⟨x, ⟨hxK, hx01⟩, hxB⟩ := (hinf'.sdiff ((hB₁.union hB₂).union hB₃)).nonempty
  have hxI := hKI hxK
  refine ⟨x, hxK, hx01, fun s t hs he => hxB ?_, fun s t hs he => hxB ?_,
    fun h hh hN he => hxB ?_⟩
  · exact Or.inl (Or.inl (mem_biUnion (mem_tails_of_eq hs) ⟨hxI, ⟨s, hs⟩, he⟩))
  · exact Or.inl (Or.inr (mem_biUnion (mem_tails_of_eq hs) ⟨hxK, ⟨s, hs⟩, he⟩))
  · exact Or.inr (mem_biUnion (s := {h : List κ | h.length < N}) hN ⟨hxI, hh, he⟩)

/-- Choice of the radius of the bump. -/
theorem exists_radius [Finite κ] {l : κ} {u' w₁ : List κ} {x y τ : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : 0 < τ) (N : ℕ)
    (h1 : ∀ s t, u' = s ++ l :: t → wordMap F t x ≠ y)
    (h2 : ∀ s t, w₁ = s ++ l :: t → wordMap F t x ≠ y)
    (h3 : ∀ h : List κ, h ≠ [] → h.length < N → wordMap F h y ≠ y) :
    ∃ r > 0, 0 < y - r ∧ y + r < 1 ∧ 2 * r ≤ τ ∧
      (∀ s t, u' = s ++ l :: t → r < |wordMap F t x - y|) ∧
      (∀ s t, w₁ = s ++ l :: t → r < |wordMap F t x - y|) ∧
      ∀ h : List κ, h ≠ [] → h.length < N → 4 * r < |wordMap F h y - y| := by
  apply exists_pos_of_eventually
  have tails_ev : ∀ w : List κ, (∀ s t, w = s ++ l :: t → wordMap F t x ≠ y) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ {t : List κ | t ∈ w.tails},
        (∃ s, w = s ++ l :: t) → r < |wordMap F t x - y| := by
    intro w hw
    refine ((List.finite_toSet _).eventually_all).2 fun t _ => ?_
    by_cases hst : ∃ s, w = s ++ l :: t
    · obtain ⟨s, hs⟩ := hst
      filter_upwards [eventually_lt (abs_pos.2 (sub_ne_zero.2 (hw s t hs)))] with r hr _
        using hr
    · exact Eventually.of_forall fun r h => absurd h hst
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h ∈ {h : List κ | h.length < N}, h ≠ [] →
      4 * r < |wordMap F h y - y| := by
    refine ((List.finite_length_lt _ N).eventually_all).2 fun h hh => ?_
    by_cases hh0 : h = []
    · exact Eventually.of_forall fun r h' => absurd hh0 h'
    · filter_upwards [eventually_lt (div_pos (abs_pos.2 (sub_ne_zero.2 (h3 h hh0 hh)))
        (by norm_num : (0 : ℝ) < 4))] with r hr _
      linarith
  filter_upwards [tails_ev u' h1, tails_ev w₁ h2, e3, eventually_lt hy.1,
    eventually_lt (sub_pos.2 hy.2), eventually_lt (half_pos hτ)] with r r1 r2 r3 r4 r5 r6
  exact ⟨by linarith, by linarith, by linarith, fun s t hs => r1 t (mem_tails_of_eq hs) ⟨s, hs⟩,
    fun s t hs => r2 t (mem_tails_of_eq hs) ⟨s, hs⟩, fun h hh0 hh => r3 h hh hh0⟩

end Generic

/-- The bump `β = A ψ((· - y) / r)` with small amplitude `A`. -/
theorem exists_bump {y r τ c' : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hc' : c' < 1) (k : ℕ) :
    ∃ β : ℝ → ℝ, ∃ A > 0, ContDiff ℝ ∞ β ∧ (∀ z, z ∉ Icc (y - r) (y + r) → β z = 0) ∧
      β y = A ∧ (∀ z, |β z| ≤ A) ∧ A / (1 - c') < r ∧
      (∀ i ≤ k, ∀ z, |iteratedDeriv i β z| ≤ τ) ∧ (∀ z, |β z| ≤ τ) ∧
      ∀ z, |deriv β z| ≤ τ := by
  obtain ⟨M, hM0, hM⟩ := Bump.exists_iteratedDeriv_bound y r hr (max k 1)
  have h1c : 0 < 1 - c' := sub_pos.2 hc'
  set A := min (τ / (M + 1)) ((1 - c') * r / 2)
  have hA : 0 < A := lt_min (by positivity) (by positivity)
  have hAM : A * M ≤ τ := by
    calc A * M ≤ τ / (M + 1) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM0
      _ ≤ τ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  have hAr : A / (1 - c') < r := by
    rw [div_lt_iff₀ h1c]
    have := min_le_right (τ / (M + 1)) ((1 - c') * r / 2)
    nlinarith
  refine ⟨Bump.fn ⟨A, y, r, hA.le, hr⟩, A, hA, Bump.fn_contDiff _, ?_, Bump.fn_center _, ?_,
    hAr, ?_, ?_, ?_⟩
  · intro z hz
    apply Bump.fn_eq_zero_of_notMem
    rw [Bump.mem_supp_iff]
    exact fun h => hz h.2
  · intro z
    rw [abs_of_nonneg (Bump.fn_nonneg _ z)]
    exact Bump.fn_le _ z
  · intro i hi z
    exact (hM A hA.le i (hi.trans (le_max_left _ _)) z).trans hAM
  · intro z
    simpa using (hM A hA.le 0 (Nat.zero_le _) z).trans hAM
  · intro z
    simpa [iteratedDeriv_one] using (hM A hA.le 1 (le_max_right _ _) z).trans hAM

section Pert

variable {ι : Type*} {f : ι → ℝ → ℝ} {v : List ι} {m : ℕ} {b b' : Fin m → ℝ → ℝ}
  {j : Fin m} {β : ℝ → ℝ}

theorem pert_eq (h1 : ∀ z, b' j z = b j z + β z) : b' j = fun z => b j z + β z := funext h1

theorem pert_adm {δ τ : ℝ} (hb : Adm δ b) (hτ : 0 ≤ τ) (h1 : ∀ z, b' j z = b j z + β z)
    (h2 : ∀ j', j' ≠ j → b' j' = b j') (hβ : ContDiff ℝ ∞ β)
    (hβ0 : ∀ z, z ∉ Ioo (0 : ℝ) 1 → β z = 0) (hβτ : ∀ z, |β z| ≤ τ)
    (hβd : ∀ z, |deriv β z| ≤ τ) : Adm (δ + τ) b' := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    rw [pert_eq h1]
    obtain ⟨hs, h0, hab, had⟩ := hb j'
    refine ⟨hs.add hβ, fun z hz => by simp only [h0 z hz, hβ0 z hz, add_zero], fun z => ?_,
      fun z => ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (hab z) (hβτ z))
    · rw [deriv_fun_add ((hs.differentiable (by simp)) z) ((hβ.differentiable (by simp)) z)]
      exact (abs_add_le _ _).trans (add_le_add (had z) (hβd z))
  · rw [h2 j' hj]
    exact adm_mono hb (by linarith) j'

theorem pert_iteratedDeriv {τ : ℝ} {k : ℕ} (hτ : 0 ≤ τ) (h1 : ∀ z, b' j z = b j z + β z)
    (h2 : ∀ j', j' ≠ j → b' j' = b j') (hβk : ∀ i ≤ k, ∀ z, |iteratedDeriv i β z| ≤ τ) :
    ∀ j', ∀ i ≤ k, ∀ y, |iteratedDeriv i (fun z => b' j' z - b j' z) y| ≤ τ := by
  intro j' i hi y
  by_cases hj : j' = j
  · subst hj
    have : (fun z => b' j' z - b j' z) = β := funext fun z => by rw [h1 z]; ring
    rw [this]
    exact hβk i hi y
  · rw [h2 j' hj]
    simpa using hτ

theorem pert_outside {U : Set ℝ} (h1 : ∀ z, b' j z = b j z + β z)
    (h2 : ∀ j', j' ≠ j → b' j' = b j') (hβU : ∀ z, z ∉ U → β z = 0) :
    ∀ j' y, y ∉ U → b' j' y = b j' y := by
  intro j' y hy
  by_cases hj : j' = j
  · subst hj
    rw [h1 y, hβU y hy, add_zero]
  · rw [h2 j' hj]

theorem ext_pert_self (h1 : ∀ z, b' j z = b j z + β z) (z : ℝ) :
    ext f v b' (Sum.inr j) z = ext f v b (Sum.inr j) z + β z := by
  simp only [ext_inr, h1]; ring

theorem ext_pert_ne (h2 : ∀ j', j' ≠ j → b' j' = b j') {c : ι ⊕ Fin m}
    (hc : c ≠ Sum.inr j) (z : ℝ) : ext f v b' c z = ext f v b c z := by
  cases c with
  | inl i => rfl
  | inr j' =>
    have : j' ≠ j := fun h => hc (h ▸ rfl)
    simp only [ext_inr, h2 j' this]

end Pert

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {v : List ι} {K' : Set ℝ} {m : ℕ}
  {δs c' : ℝ} {V : Set ℝ}

/-- The bump step in reduced form: the words are `a_j u'` and `w₁`, where `w₁` does not begin with
`a_j`, and their maps agree on `K'`. -/
theorem core [Fintype ι] (hS : Setup α f v K' m δs c' V) (hinf : K'.Infinite)
    {b : Fin m → ℝ → ℝ} {δ τ : ℝ} (hb : Adm δ b) (hτ : 0 < τ) (hδτ : δ + τ ≤ δs) {j : Fin m}
    {u' w₁ : List (ι ⊕ Fin m)} (hw₁ : ∀ s t, w₁ = s ++ Sum.inr j :: t → s ≠ [])
    (heq : ∀ x ∈ K', wordMap (ext f v b) (Sum.inr j :: u') x = wordMap (ext f v b) w₁ x)
    (N k : ℕ) :
    ∃ (b' : Fin m → ℝ → ℝ) (U : Set ℝ) (x : ℝ), Adm (δ + τ) b' ∧
      (∀ j, ∀ i ≤ k, ∀ y, |iteratedDeriv i (fun z => b' j z - b j z) y| ≤ τ) ∧
      (∀ j y, y ∉ U → b' j y = b j y) ∧ IsCompact U ∧ U ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ y ∈ U, ∀ z ∈ U, |y - z| ≤ τ) ∧ x ∈ K' ∧
      wordMap (ext f v b') (Sum.inr j :: u') x ≠ wordMap (ext f v b') w₁ x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N →
        Disjoint (wordMap (ext f v b') h '' U) U := by
  have hbs : Adm δs b := adm_mono hb (by linarith)
  have hn := hS.nice b hbs
  have hKI : K' ⊆ I := hS.K_sub.trans hS.V_sub
  obtain ⟨x, hxK, hx01, hx1, hx2, hx3⟩ := exists_good_point hn hKI hinf hw₁ heq N
  have hy01 : wordMap (ext f v b) u' x ∈ Ioo (0 : ℝ) 1 := hn.word_mapsTo_Ioo u' hx01
  have hyI : wordMap (ext f v b) u' x ∈ I := Ioo_subset_Icc_self hy01
  obtain ⟨r, hr, hry0, hry1, hrτ, hr1, hr2, hr3⟩ := exists_radius hy01 hτ N hx1 hx2 hx3
  obtain ⟨β, A, hA, hβ, hβ0, hβy, hβA, hAr, hβk, hβτ, hβd⟩ :=
    exists_bump (y := wordMap (ext f v b) u' x) hr hτ hn.lt_one k
  have hUsub : Icc (wordMap (ext f v b) u' x - r) (wordMap (ext f v b) u' x + r) ⊆ Ioo 0 1 :=
    Icc_subset_Ioo hry0 hry1
  obtain ⟨b', h1, h2⟩ : ∃ b' : Fin m → ℝ → ℝ, (∀ z, b' j z = b j z + β z) ∧
      ∀ j', j' ≠ j → b' j' = b j' :=
    ⟨Function.update b j (fun z => b j z + β z), fun z => by simp,
      fun j' hj => Function.update_of_ne hj _ _⟩
  have hb'adm : Adm (δ + τ) b' :=
    pert_adm hb hτ.le h1 h2 hβ (fun z hz => hβ0 z fun hzU => hz (hUsub hzU)) hβτ hβd
  have hn' := hS.nice b' (adm_mono hb'adm hδτ)
  have hβfar : ∀ z, r < |z - wordMap (ext f v b) u' x| → β z = 0 := fun z hz =>
    hβ0 z fun hzU => by
      have : |z - wordMap (ext f v b) u' x| ≤ r :=
        abs_sub_le_iff.2 ⟨by linarith [hzU.2], by linarith [hzU.1]⟩
      linarith
  have hcongr : ∀ w : List (ι ⊕ Fin m), (∀ s t, w = s ++ Sum.inr j :: t →
      r < |wordMap (ext f v b) t x - wordMap (ext f v b) u' x|) →
      wordMap (ext f v b') w x = wordMap (ext f v b) w x := by
    intro w hw
    apply wordMap_congr_of_splits
    intro s c t hst
    by_cases hc : c = Sum.inr j
    · subst hc
      rw [ext_pert_self h1, hβfar _ (hw s t hst), add_zero]
    · exact ext_pert_ne h2 hc _
  have hu' : wordMap (ext f v b') u' x = wordMap (ext f v b) u' x := hcongr u' hr1
  have hw₁' : wordMap (ext f v b') w₁ x = wordMap (ext f v b) w₁ x := hcongr w₁ hr2
  have hclose : ∀ i, ∀ z ∈ I, |ext f v b' i z - ext f v b i z| ≤ A := by
    intro i z _
    by_cases hc : i = Sum.inr j
    · subst hc
      rw [ext_pert_self h1]
      simpa using hβA z
    · rw [ext_pert_ne h2 hc, sub_self, abs_zero]
      exact hA.le
  refine ⟨b', Icc (wordMap (ext f v b) u' x - r) (wordMap (ext f v b) u' x + r), x, hb'adm,
    pert_iteratedDeriv hτ.le h1 h2 hβk, pert_outside h1 h2 hβ0, isCompact_Icc, hUsub, ?_, hxK,
    ?_, ?_⟩
  · intro p hp q hq
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  · show ext f v b' (Sum.inr j) (wordMap (ext f v b') u' x) ≠ wordMap (ext f v b') w₁ x
    rw [hu', hw₁', ← heq x hxK, ext_pert_self h1, hβy]
    show ext f v b (Sum.inr j) (wordMap (ext f v b) u' x) + A ≠
      ext f v b (Sum.inr j) (wordMap (ext f v b) u' x)
    intro he
    linarith
  · intro h hh0 hhN
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpU
    have hpI : p ∈ I := Ioo_subset_Icc_self (hUsub hp)
    have e1 := hr3 h hh0 hhN
    have e2 := hn.word_lip_one h hpI hyI
    have e3 := hn.word_close hn'.mapsTo hA.le hclose h hpI
    have e4 : |p - wordMap (ext f v b) u' x| ≤ r :=
      abs_sub_le_iff.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have e5 : |wordMap (ext f v b') h p - wordMap (ext f v b) u' x| ≤ r :=
      abs_sub_le_iff.2 ⟨by linarith [hpU.2], by linarith [hpU.1]⟩
    have e6 := abs_sub_le (wordMap (ext f v b) h (wordMap (ext f v b) u' x))
      (wordMap (ext f v b) h p) (wordMap (ext f v b) u' x)
    have e7 := abs_sub_le (wordMap (ext f v b) h p) (wordMap (ext f v b') h p)
      (wordMap (ext f v b) u' x)
    rw [abs_sub_comm] at e2 e3
    linarith

/-- A separation of two words at a point of `I` survives a common prefix. -/
theorem lift_prefix {κ : Type*} {F : κ → ℝ → ℝ} {c : ℝ} (hn : NiceSys F c) (p : List κ)
    {a w : List κ} {x : ℝ} (hx : x ∈ I) (h : wordMap F a x ≠ wordMap F w x) :
    wordMap F (p ++ a) x ≠ wordMap F (p ++ w) x := by
  rw [wordMap_append, wordMap_append]
  exact fun he => h (hn.word_injOn p (hn.word_mapsTo a hx) (hn.word_mapsTo w hx) he)

/-- The conclusion of `StepProperty` for given data. -/
def StepConclusion (f : ι → ℝ → ℝ) (v : List ι) (K' : Set ℝ) {m : ℕ} (b : Fin m → ℝ → ℝ)
    (δ τ : ℝ) (u w : List (ι ⊕ Fin m)) (N k : ℕ) : Prop :=
  ∃ (b' : Fin m → ℝ → ℝ) (U : Set ℝ) (x : ℝ), Adm (δ + τ) b' ∧
    (∀ j, ∀ i ≤ k, ∀ y, |iteratedDeriv i (fun z => b' j z - b j z) y| ≤ τ) ∧
    (∀ j y, y ∉ U → b' j y = b j y) ∧ IsCompact U ∧ U ⊆ Ioo (0 : ℝ) 1 ∧
    (∀ y ∈ U, ∀ z ∈ U, |y - z| ≤ τ) ∧ x ∈ K' ∧
    wordMap (ext f v b') u x ≠ wordMap (ext f v b') w x ∧
    ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N →
      Disjoint (wordMap (ext f v b') h '' U) U

theorem StepConclusion.symm {b : Fin m → ℝ → ℝ} {δ τ : ℝ} {u w : List (ι ⊕ Fin m)} {N k : ℕ}
    (h : StepConclusion f v K' b δ τ u w N k) : StepConclusion f v K' b δ τ w u N k := by
  obtain ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7, Ne.symm h8, h9⟩

/-- The bump step after cancelling a common prefix `p`. -/
theorem core_prefix [Fintype ι] (hS : Setup α f v K' m δs c' V) (hinf : K'.Infinite)
    {b : Fin m → ℝ → ℝ} {δ τ : ℝ} (hb : Adm δ b) (hτ : 0 < τ) (hδτ : δ + τ ≤ δs) {j : Fin m}
    (p : List (ι ⊕ Fin m)) {u' w₁ : List (ι ⊕ Fin m)}
    (hw₁ : ∀ s t, w₁ = s ++ Sum.inr j :: t → s ≠ [])
    (heq : ∀ x ∈ K', wordMap (ext f v b) (Sum.inr j :: u') x = wordMap (ext f v b) w₁ x)
    (N k : ℕ) : StepConclusion f v K' b δ τ (p ++ Sum.inr j :: u') (p ++ w₁) N k := by
  obtain ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := core hS hinf hb hτ hδτ hw₁ heq N k
  have hn' := hS.nice b' (adm_mono h1 hδτ)
  exact ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7,
    lift_prefix hn' p ((hS.K_sub.trans hS.V_sub) h7) h8, h9⟩

/-- A word beginning with a letter other than `l` has no splitting `[] ++ l :: t`. -/
theorem split_ne_nil {κ : Type*} {l c : κ} (hc : c ≠ l) {w : List κ} :
    ∀ s t, c :: w = s ++ l :: t → s ≠ [] := by
  rintro s t he rfl
  simp only [List.nil_append, List.cons.injEq] at he
  exact hc he.1

/-- The step property below the threshold. -/
theorem step [Fintype ι] (hS : Setup α f v K' m δs c' V) (hinf : K'.Infinite) :
    StepProperty f v m K' δs := by
  intro b δ τ hb hτ hδτ u w huv N k
  show StepConclusion f v K' b δ τ u w N k
  have hbs : Adm δs b := adm_mono hb (by linarith)
  have hn := hS.nice b hbs
  have hKI : K' ⊆ I := hS.K_sub.trans hS.V_sub
  by_cases hcase : ∃ x ∈ K', wordMap (ext f v b) u x ≠ wordMap (ext f v b) w x
  · obtain ⟨x, hxK, hx⟩ := hcase
    exact ⟨b, ∅, x, adm_mono hb (by linarith), fun j i _ y => by simpa using hτ.le,
      fun _ _ _ => rfl, isCompact_empty, empty_subset _, fun _ h => absurd h (notMem_empty _),
      hxK, hx, fun h _ _ => by simp⟩
  have hcase' : ∀ x ∈ K', wordMap (ext f v b) u x = wordMap (ext f v b) w x :=
    fun x hx => not_not.1 fun h => hcase ⟨x, hx, h⟩
  obtain ⟨p, u₁, w₁, rfl, rfl, hne⟩ := Words.exists_common_prefix u w
  have h1 : ∀ x ∈ K', wordMap (ext f v b) u₁ x = wordMap (ext f v b) w₁ x := fun x hx =>
    hn.word_injOn p (hn.word_mapsTo u₁ (hKI hx)) (hn.word_mapsTo w₁ (hKI hx))
      (by simpa only [wordMap_append, Function.comp_apply] using hcase' x hx)
  have hfix : ∀ g : List (ι ⊕ Fin m), g ≠ [] → ¬ ∀ x ∈ K', wordMap (ext f v b) g x = x := by
    intro g hg hall
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hinf.nontrivial
    exact hne (hn.word_fixed_unique hg (hKI hx₁) (hKI hx₂) (hall x₁ hx₁) (hall x₂ hx₂))
  obtain ⟨c₁, u', rfl⟩ : ∃ c₁ u', u₁ = c₁ :: u' := by
    cases u₁ with
    | nil =>
      cases w₁ with
      | nil => exact absurd rfl huv
      | cons d w' => exact absurd (fun x hx => (h1 x hx).symm) (hfix _ (List.cons_ne_nil _ _))
    | cons c₁ u' => exact ⟨c₁, u', rfl⟩
  obtain ⟨d₁, w', rfl⟩ : ∃ d₁ w', w₁ = d₁ :: w' := by
    cases w₁ with
    | nil => exact absurd h1 (hfix _ (List.cons_ne_nil _ _))
    | cons d₁ w' => exact ⟨d₁, w', rfl⟩
  have hcd := hne c₁ d₁ u' w' rfl rfl
  rcases c₁ with i | j
  · rcases d₁ with i' | j
    · exfalso
      have hii : i ≠ i' := fun h => hcd (h ▸ rfl)
      obtain ⟨x, hx⟩ := hinf.nonempty
      have hxV := hS.K_sub hx
      have hu'V := wordMap_mapsTo_of (hS.mapsV b hbs) u' hxV
      have hw'V := wordMap_mapsTo_of (hS.mapsV b hbs) w' hxV
      have he : f i (wordMap (ext f v b) u' x) = f i' (wordMap (ext f v b) w' x) := h1 x hx
      exact Set.disjoint_left.1 (hS.disjV hii) (mem_image_of_mem (f i) hu'V)
        (by rw [he]; exact mem_image_of_mem _ hw'V)
    · exact (core_prefix hS hinf hb hτ hδτ p (split_ne_nil hcd)
        (fun x hx => (h1 x hx).symm) N k).symm
  · exact core_prefix hS hinf hb hτ hδτ p (split_ne_nil (Ne.symm hcd)) h1 N k

end SmoothDimensionDrop.BumpStepCore
