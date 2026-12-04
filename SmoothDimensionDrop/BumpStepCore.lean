module

public import SmoothDimensionDrop.Bump
public import SmoothDimensionDrop.BumpStepUniform
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# Separating two words by one bump

After cancelling a common prefix, the two words are `a_j u'` and `d w'` with `d ≠ a_j`, and
their maps agree on `K'`. A point `x ∈ K'` avoids finitely many exceptional points, and a bump
added to the copy `a_j` near `y = f_{u'}(x)` separates the two words at `x` without creating
short returns of its support. Below the threshold, a separation of two words at a point and
finitely many non-return conditions for a compact set persist under uniformly small changes of
the perturbation.
-/

namespace SmoothDimensionDrop.BumpStepCore

open Set Topology IntervalGeometry BumpStepWords BumpStepUniform Bumps
open scoped ContDiff

variable {κ : Type*} {F : κ → ℝ → ℝ} {c : ℝ}

theorem wordMap_split (s t : List κ) (l : κ) (x : ℝ) :
    wordMap F (s ++ l :: t) x = wordMap F s (F l (wordMap F t x)) := by
  rw [wordMap_append]; rfl

/-- Choice of the point `x ∈ K'` and the radius `r`: with `y = f_{u'}(x)`, the interval
`[y - r, y + r]` lies in `(0,1)`, the letter `l` is applied at distance more than `4 r` from `y`
along the evaluation of `u'` and of `d w'`, and nonempty words shorter than `N` move `y` by more
than `4 r`. -/
theorem exists_good_point [Finite κ] (hn : NiceSys F c) {K' : Set ℝ} (hKI : K' ⊆ I)
    (hinf : K'.Infinite) {l d : κ} (hd : d ≠ l) {u' w' : List κ}
    (heq : ∀ x ∈ K', wordMap F (l :: u') x = wordMap F (d :: w') x) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) :
    ∃ x ∈ K', ∃ r > 0, 0 < wordMap F u' x - r ∧ wordMap F u' x + r < 1 ∧ 2 * r ≤ τ ∧
      (∀ s t, u' = s ++ l :: t → 4 * r < |wordMap F t x - wordMap F u' x|) ∧
      (∀ s t, d :: w' = s ++ l :: t → 4 * r < |wordMap F t x - wordMap F u' x|) ∧
      ∀ h : List κ, h ≠ [] → h.length < N →
        4 * r < |wordMap F h (wordMap F u' x) - wordMap F u' x| := by
  set M := N + u'.length + w'.length + 2 with hM
  set P := ⋃ g ∈ {g : List κ | g.length < M}, {z | z ∈ I ∧ g ≠ [] ∧ wordMap F g z = z}
  have hP : P.Finite := (List.finite_length_lt κ M).biUnion fun g _ =>
    Set.Subsingleton.finite fun z₁ h₁ z₂ h₂ =>
      hn.word_fixed_unique h₁.2.1 h₁.1 h₂.1 h₁.2.2 h₂.2.2
  have hfin (w : List κ) {S : Set ℝ} (hS : S.Finite) : {x | x ∈ I ∧ wordMap F w x ∈ S}.Finite :=
    (hS.subset (image_subset_iff.2 fun x hx => hx.2)).of_finite_image
      ((hn.word_injOn w).mono fun x hx => hx.1)
  obtain ⟨x, hxK, hxB⟩ :=
    (hinf.sdiff ((hfin u' ((hP.insert 1).insert 0)).union (hfin (d :: w') hP))).nonempty
  have hxI := hKI hxK
  set y := wordMap F u' x
  have hyI : y ∈ I := mapsTo_wordMap hn.mapsTo u' hxI
  have hyP (g : List κ) (hg : g ≠ []) (hgM : g.length < M) : wordMap F g y ≠ y := fun he =>
    hxB (Or.inl ⟨hxI, Or.inr (Or.inr (mem_biUnion hgM ⟨hyI, hg, he⟩))⟩)
  have hy0 : 0 < y := hyI.1.lt_of_ne fun h => hxB (Or.inl ⟨hxI, Or.inl h.symm⟩)
  have hy1 : y < 1 := hyI.2.lt_of_ne fun h => hxB (Or.inl ⟨hxI, Or.inr (Or.inl h)⟩)
  have ev (a : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), a ≠ y → 4 * r < |a - y| := by
    rcases eq_or_ne a y with rfl | ha
    · exact .of_forall fun _ h => absurd rfl h
    · filter_upwards [eventually_lt (div_pos (abs_pos.2 (sub_ne_zero.2 ha)) four_pos)] with r hr _
      linarith
  obtain ⟨r, h1, h2, h3, h4, hr : 0 < r⟩ := (((List.finite_length_lt κ M).eventually_all.2
    fun g _ => (ev (wordMap F g x)).and (ev (wordMap F g y))).and ((eventually_lt hy0).and
      ((eventually_lt (sub_pos.2 hy1)).and ((eventually_lt (half_pos hτ)).and
        self_mem_nhdsWithin)))).exists
  refine ⟨x, hxK, r, hr, by linarith, by linarith, by linarith, fun s t hs => ?_,
    fun s t hs => ?_, fun h hh hN => (h1 h (show h.length < M by omega)).2 (hyP h hh (by omega))⟩
  · have hlen := congrArg List.length hs
    simp only [List.length_append, List.length_cons] at hlen
    refine (h1 t (show t.length < M by omega)).1 fun he =>
      hyP (s ++ [l]) (by simp) (by simp; omega) ?_
    calc wordMap F (s ++ [l]) y = wordMap F s (F l (wordMap F t x)) := by
          rw [wordMap_split s [] l y, he]; rfl
      _ = y := by rw [← wordMap_split, ← hs]
  · have hlen := congrArg List.length hs
    simp only [List.length_append, List.length_cons] at hlen
    refine (h1 t (show t.length < M by omega)).1 fun he => hxB (Or.inr ⟨hxI,
      mem_biUnion (show s.length < M by omega) ⟨mapsTo_wordMap hn.mapsTo _ hxI, ?_, ?_⟩⟩)
    · rintro rfl
      exact hd (List.cons.inj hs).1
    calc wordMap F s (wordMap F (d :: w') x) = wordMap F s (F l (wordMap F t x)) := by
          rw [← heq x hxK, he]; rfl
      _ = wordMap F (d :: w') x := by rw [hs, wordMap_split]

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {v : List ι} {K' : Set ℝ} {m : ℕ} {δs c' : ℝ}

/-- Uniformly `e`-close perturbations give uniformly `e`-close generators. -/
theorem ext_close {b b' : Fin m → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ j y, |b' j y - b j y| ≤ e) (i : ι ⊕ Fin m) (z : ℝ) :
    |ext f v b' i z - ext f v b i z| ≤ e := by
  rcases i with i | j <;> simp [Bumps.ext, he, h]

/-- The bump step for the words `p a_j u'` and `p d w'`, where `d ≠ a_j` and the maps of `a_j u'`
and `d w'` agree on `K'`. -/
theorem core [Fintype ι] (hS : Setup α f v K' m δs c') (hinf : K'.Infinite)
    {b : Fin m → ℝ → ℝ} {δ τ : ℝ} (hb : Adm δ b) (hτ : 0 < τ) (hδτ : δ + τ ≤ δs) {j : Fin m}
    {d : ι ⊕ Fin m} (hd : d ≠ Sum.inr j) (p : List (ι ⊕ Fin m)) {u' w' : List (ι ⊕ Fin m)}
    (heq : ∀ x ∈ K', wordMap (ext f v b) (Sum.inr j :: u') x = wordMap (ext f v b) (d :: w') x)
    (N k : ℕ) :
    ∃ (b' : Fin m → ℝ → ℝ) (U : Set ℝ) (x : ℝ), Adm (δ + τ) b' ∧
      (∀ j, ∀ i ≤ k, ∀ y, |iteratedDeriv i (fun z => b' j z - b j z) y| ≤ τ) ∧
      (∀ j y, y ∉ U → b' j y = b j y) ∧ IsCompact U ∧ U ⊆ I ∧
      (∀ y ∈ U, ∀ z ∈ U, |y - z| ≤ τ) ∧ x ∈ K' ∧
      wordMap (ext f v b') (p ++ Sum.inr j :: u') x ≠ wordMap (ext f v b') (p ++ d :: w') x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N →
        Disjoint (wordMap (ext f v b') h '' U) U := by
  classical
  have hn := hS.nice b (adm_mono hb (by linarith))
  obtain ⟨x, hxK, r, hr, hry0, hry1, hrτ, hr1, hr2, hr3⟩ :=
    exists_good_point hn hS.KI hinf hd heq hτ N
  have hxI := hS.KI hxK
  set y := wordMap (ext f v b) u' x
  have hU : Metric.closedBall y r ⊆ Ioo 0 1 := Real.closedBall_eq_Icc ▸ Icc_subset_Ioo hry0 hry1
  set ε := min τ ((1 - c') * r)
  have hε : 0 < ε := lt_min hτ (mul_pos (sub_pos.2 hn.lt_one) hr)
  obtain ⟨β, hβ, hβ0, hβy, hβk⟩ := exists_bump (y := y) hr hε (k + 1)
  have hγ (j' : Fin m) : ContDiff ℝ ∞ (fun z => if j' = j then β z else 0) ∧
      (∀ z, r < |z - y| → (if j' = j then β z else 0) = 0) ∧
      ∀ i ≤ k + 1, ∀ z, |iteratedDeriv i (fun z => if j' = j then β z else 0) z| ≤ ε := by
    split_ifs
    exacts [⟨hβ, hβ0, hβk⟩, ⟨contDiff_const, fun _ _ => rfl, fun i _ z => by simp [hε.le]⟩]
  have hγ0 (j' : Fin m) (z : ℝ) : |if j' = j then β z else 0| ≤ ε := by
    simpa using (hγ j').2.2 0 (Nat.zero_le _) z
  set b' : Fin m → ℝ → ℝ := fun j' z => b j' z + if j' = j then β z else 0
  have hb' : Adm (δ + τ) b' := fun j' => by
    obtain ⟨hs, h0, hab, had⟩ := hb j'
    refine ⟨hs.add (hγ j').1, fun z hz => ?_, fun z => ?_, fun z => ?_⟩
    · show b j' z + _ = 0
      rw [h0 z hz, (hγ j').2.1 z (not_le.1 fun h => hz (hU h)), add_zero]
    · exact (abs_add_le _ _).trans (add_le_add (hab z) ((hγ0 j' z).trans (min_le_left _ _)))
    · rw [deriv_fun_add ((hs.differentiable (by simp)) z)
        (((hγ j').1.differentiable (by simp)) z)]
      refine (abs_add_le _ _).trans (add_le_add (had z) ?_)
      simpa using ((hγ j').2.2 1 (by omega) z).trans (min_le_left _ _)
  have hn' := hS.nice b' (adm_mono hb' hδτ)
  have hext (c : ι ⊕ Fin m) (z : ℝ) :
      ext f v b' c z = ext f v b c z + if c = Sum.inr j then β z else 0 := by
    rcases c with i | j' <;> simp [Bumps.ext, b', add_assoc]
  have hcongr (w : List (ι ⊕ Fin m)) (hw : ∀ s t, w = s ++ Sum.inr j :: t →
      4 * r < |wordMap (ext f v b) t x - y|) :
      wordMap (ext f v b') w x = wordMap (ext f v b) w x :=
    wordMap_congr_of_splits fun s c t hst => by
      rw [hext]
      split_ifs with hc
      · subst hc
        rw [hβ0 _ (by linarith [hw s t hst]), add_zero]
      · rw [add_zero]
  refine ⟨b', Metric.closedBall y r, x, hb', fun j' i hi z => ?_, fun j' z hz => ?_,
    isCompact_closedBall _ _, hU.trans Ioo_subset_Icc_self, fun z hz z' hz' =>
      (Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hz hz').trans
        ((Metric.diam_closedBall hr.le).trans hrτ), hxK, ?_, ?_⟩
  · simpa [b'] using ((hγ j').2.2 i (by omega) z).trans (min_le_left _ _)
  · simp [b', (hγ j').2.1 z (not_le.1 hz)]
  · rw [wordMap_append, wordMap_append]
    intro he
    have : ext f v b' (Sum.inr j) (wordMap (ext f v b') u' x) =
        ext f v b (Sum.inr j) (wordMap (ext f v b) u' x) :=
      (hn'.word_injOn p (mapsTo_wordMap hn'.mapsTo _ hxI) (mapsTo_wordMap hn'.mapsTo _ hxI)
        he).trans ((hcongr _ hr2).trans (heq x hxK).symm)
    rw [hcongr u' hr1, hext] at this
    exact hβy (by simpa using this)
  · intro h hh0 hhN
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq : |q - y| ≤ r, rfl⟩ (hqU : |_ - y| ≤ r)
    have hqI : q ∈ I := Ioo_subset_Icc_self (hU hq)
    have e2 := hn.word_lip_one h hqI (Ioo_subset_Icc_self (hU (Metric.mem_closedBall_self hr.le)))
    have e3 := hn.word_close hn'.mapsTo hr.le (fun c z _ => (ext_close hε.le
      (fun j' z => by simpa [b'] using hγ0 j' z) c z).trans (min_le_right _ _)) h hqI
    have e6 := abs_sub_le (wordMap (ext f v b) h y) (wordMap (ext f v b) h q) y
    have e7 := abs_sub_le (wordMap (ext f v b) h q) (wordMap (ext f v b') h q) y
    rw [abs_sub_comm] at e2 e3
    linarith [hr3 h hh0 hhN]

/-- The step and stability properties below the threshold. -/
theorem step [Fintype ι] (hS : Setup α f v K' m δs c') (hinf : K'.Infinite) :
    StepProperty f v m K' δs := by
  refine ⟨fun b δ τ hb hτ hδτ u w huv N k => ?_,
    fun b' U x u w N hb' hU hUI hx hne hdisj => ?_⟩
  swap
  · have hn' := hS.nice b' hb'
    set F' := ext f v b'
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * e < |wordMap F' u x - wordMap F' w x| ∧
        ∀ h ∈ {h : List (ι ⊕ Fin m) | h.length < N ∧ h ≠ []},
          ∀ a ∈ wordMap F' h '' U, ∀ z ∈ U, e < |a - z| := by
      refine ((eventually_lt (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))).mono fun e he => by
        linarith).and (((List.finite_length_lt _ N).subset fun h hh => hh.1).eventually_all.2
          fun h hh => eventually_lt_abs_sub (hU.image_of_continuousOn ?_) hU (hdisj h hh.2 hh.1))
      exact (LipschitzOnWith.of_dist_le' (K := 1) fun y hy z hz => by
        simpa [Real.dist_eq] using hn'.word_lip_one h (hUI hy) (hUI hz)).continuousOn
    obtain ⟨e, ⟨he1, he2⟩, he : 0 < e⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1c : 0 < 1 - c' := sub_pos.2 hn'.lt_one
    refine ⟨(1 - c') * e, mul_pos h1c he, fun b'' hb'' hclose => ?_⟩
    have hcl (g : List (ι ⊕ Fin m)) (y : ℝ) (hy : y ∈ I) :
        |wordMap (ext f v b'') g y - wordMap F' g y| ≤ e :=
      hn'.word_close (hS.nice b'' hb'').mapsTo he.le
        (fun i z _ => ext_close (mul_pos h1c he).le hclose i z) g hy
    refine ⟨fun heq => ?_, fun h hh0 hh => ?_⟩
    · have h1 := hcl u x (hS.KI hx)
      have h2 := hcl w x (hS.KI hx)
      rw [heq, abs_sub_comm] at h1
      have h3 := abs_sub_le (wordMap F' u x) (wordMap (ext f v b'') w x) (wordMap F' w x)
      linarith
    · rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hyU
      have h1 := he2 h ⟨hh, hh0⟩ _ (mem_image_of_mem _ hy) _ hyU
      have h2 := hcl h y (hUI hy)
      rw [abs_sub_comm] at h2
      linarith
  have hbs : Adm δs b := adm_mono hb (by linarith)
  have hn := hS.nice b hbs
  by_cases hcase : ∃ x ∈ K', wordMap (ext f v b) u x ≠ wordMap (ext f v b) w x
  · obtain ⟨x, hxK, hx⟩ := hcase
    exact ⟨b, ∅, x, adm_mono hb (by linarith), fun j i _ y => by simpa using hτ.le,
      fun _ _ _ => rfl, isCompact_empty, empty_subset _, fun _ h => absurd h (notMem_empty _),
      hxK, hx, fun h _ _ => by simp⟩
  push Not at hcase
  obtain ⟨p, u₁, w₁, rfl, rfl, hne⟩ := Words.exists_common_prefix u w
  have h1 : ∀ x ∈ K', wordMap (ext f v b) u₁ x = wordMap (ext f v b) w₁ x := fun x hx =>
    hn.word_injOn p (mapsTo_wordMap hn.mapsTo u₁ (hS.KI hx))
      (mapsTo_wordMap hn.mapsTo w₁ (hS.KI hx))
      (by simpa only [wordMap_append, Function.comp_apply] using hcase x hx)
  have hfix : ∀ g : List (ι ⊕ Fin m), g ≠ [] → ¬ ∀ x ∈ K', wordMap (ext f v b) g x = x := by
    intro g hg hall
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hinf.nontrivial
    exact hne (hn.word_fixed_unique hg (hS.KI hx₁) (hS.KI hx₂) (hall x₁ hx₁) (hall x₂ hx₂))
  rcases u₁ with _ | ⟨c₁, u'⟩ <;> rcases w₁ with _ | ⟨d₁, w'⟩
  · exact absurd rfl huv
  · exact absurd (fun x hx => (h1 x hx).symm) (hfix _ (List.cons_ne_nil _ _))
  · exact absurd h1 (hfix _ (List.cons_ne_nil _ _))
  have hcd := hne c₁ d₁ u' w' rfl rfl
  rcases c₁ with i | j
  · rcases d₁ with i' | j
    · obtain ⟨x, hx⟩ := hinf.nonempty
      exact absurd (h1 x hx) (hS.sep b hbs i i' (fun h => hcd (h ▸ rfl)) u' w' x hx)
    · obtain ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        core hS hinf hb hτ hδτ hcd p (fun x hx => (h1 x hx).symm) N k
      exact ⟨b', U, x, h1, h2, h3, h4, h5, h6, h7, h8.symm, h9⟩
  · exact core hS hinf hb hτ hδτ (Ne.symm hcd) p h1 N k

end SmoothDimensionDrop.BumpStepCore
