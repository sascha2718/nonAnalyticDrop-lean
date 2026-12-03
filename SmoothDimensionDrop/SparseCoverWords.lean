module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Words for the covering argument of Lemma 3.1: Lipschitz constants of word maps,
admissible codings of points of the attractor, and words cut into blocks. -/

namespace SmoothDimensionDrop.SparseCover

open Set

variable {ι κ σ : Type*}

/-! ### Lipschitz constants of word maps -/

/-- A secant bound on `I` bounds the Lipschitz constant on `I`. -/
theorem intervalLip_le_of {g : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ b * |x - y|) : intervalLip g ≤ b := by
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h _ hx _ hy)

/-- Lipschitz constants on `I` are nonnegative. -/
theorem intervalLip_nonneg (g : ℝ → ℝ) : 0 ≤ intervalLip g :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, y, -, -, rfl⟩; positivity)

variable {α : ℝ} {F : σ → ℝ → ℝ}

/-- Word maps of regular branches are `1`-Lipschitz on `I`. -/
theorem abs_wordMap_sub_le (hF : ∀ a, RegularBranch α (F a)) (w : List σ) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : |wordMap F w x - wordMap F w y| ≤ |x - y| := by
  simpa using IntervalGeometry.word_distance hF zero_le_one (fun a => (hF a).2.2.2.1.le) w hx hy

/-- `‖f_w‖ ≤ 1`. -/
theorem wordLip_le_one (hF : ∀ a, RegularBranch α (F a)) (w : List σ) :
    intervalLip (wordMap F w) ≤ 1 :=
  intervalLip_le_of fun x hx y hy => by simpa using abs_wordMap_sub_le hF w hx hy

/-- Submultiplicativity `‖f_{uw}‖ ≤ ‖f_u‖ ‖f_w‖`. -/
theorem wordLip_append_le (hF : ∀ a, RegularBranch α (F a)) (u w : List σ) :
    intervalLip (wordMap F (u ++ w)) ≤ intervalLip (wordMap F u) * intervalLip (wordMap F w) := by
  apply intervalLip_le_of
  intro x hx y hy
  rw [wordMap_append]
  calc |wordMap F u (wordMap F w x) - wordMap F u (wordMap F w y)|
      ≤ intervalLip (wordMap F u) * |wordMap F w x - wordMap F w y| :=
        IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hF u)
          (IntervalGeometry.word_mapsTo hF w hx) (IntervalGeometry.word_mapsTo hF w hy)
    _ ≤ intervalLip (wordMap F u) * (intervalLip (wordMap F w) * |x - y|) :=
        mul_le_mul_of_nonneg_left
          (IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hF w) hx hy)
          (intervalLip_nonneg _)
    _ = _ := by ring

/-- Submultiplicativity for a concatenation of several words. -/
theorem wordLip_flatten_le (hF : ∀ a, RegularBranch α (F a)) (ws : List (List σ)) :
    intervalLip (wordMap F ws.flatten) ≤ (ws.map fun u => intervalLip (wordMap F u)).prod := by
  induction ws with
  | nil => simpa using wordLip_le_one hF []
  | cons u ws ih =>
    rw [List.flatten_cons, List.map_cons, List.prod_cons]
    exact (wordLip_append_le hF u _).trans (mul_le_mul_of_nonneg_left ih (intervalLip_nonneg _))

/-! ### Admissible codings -/

/-- Composing with the left inclusion of the alphabet does not change word maps. -/
theorem wordMap_map_inl (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) (u : List ι) :
    wordMap (Sum.elim f g) (u.map Sum.inl) = wordMap f u := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih]

/-- A word is admissible for a point `y` and a set `V` if every letter `inr j` of the word
is applied at a point of `V`. The letter `a` of `a :: t` is applied at `f_t(y)`. -/
def Adm (F : ι ⊕ κ → ℝ → ℝ) (V : Set ℝ) : List (ι ⊕ κ) → ℝ → Prop
  | [], _ => True
  | a :: t, y => (a.isRight → wordMap F t y ∈ V) ∧ Adm F V t y

/-- The letter at position `i` of an admissible word is applied at `f_{w_{>i}}(y)`, which
lies in `V` when the letter is `inr j`. -/
theorem Adm.mem {F : ι ⊕ κ → ℝ → ℝ} {V : Set ℝ} :
    ∀ {w : List (ι ⊕ κ)} {y : ℝ}, Adm F V w y → ∀ (i : ℕ) (hi : i < w.length),
      w[i].isRight → wordMap F (w.drop (i + 1)) y ∈ V
  | _ :: _, _, h, 0, _, hr => by simpa using h.1 hr
  | _ :: _, _, h, i + 1, hi, hr => by
    simpa using Adm.mem h.2 i (by simpa using hi) (by simpa using hr)

/-- The decomposition (3.3): every point of `K` is the image of a point of `K` under a letter,
and under a letter `inr j` only for points of `V`. -/
theorem exists_letter {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {V K : Set ℝ} {v : List ι}
    (hK : IsAttractor (Sum.elim f g) K) (hgv : ∀ j, ∀ x ∈ I, x ∉ V → g j x = wordMap f v x)
    (hv : v ≠ []) {x : ℝ} (hx : x ∈ K) :
    ∃ a z, z ∈ K ∧ Sum.elim f g a z = x ∧ (a.isRight → z ∈ V) := by
  rw [hK.eq_iUnion] at hx
  obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
  rcases a with i | j
  · exact ⟨Sum.inl i, z, hz, rfl, by simp⟩
  · by_cases hzV : z ∈ V
    · exact ⟨Sum.inr j, z, hz, rfl, fun _ => hzV⟩
    · obtain ⟨i, v', rfl⟩ := List.exists_cons_of_ne_nil hv
      refine ⟨Sum.inl i, wordMap (Sum.elim f g) (v'.map Sum.inl) z, hK.wordMap_mem _ hz, ?_,
        by simp⟩
      rw [Sum.elim_inl, Sum.elim_inr, wordMap_map_inl, hgv j z (hK.subset_I hz) hzV,
        wordMap_cons]
      rfl

/-- Every point of `K` has admissible codings of every length. -/
theorem exists_coding {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {V K : Set ℝ} {v : List ι}
    (hK : IsAttractor (Sum.elim f g) K) (hgv : ∀ j, ∀ x ∈ I, x ∉ V → g j x = wordMap f v x)
    (hv : v ≠ []) (n : ℕ) {x : ℝ} (hx : x ∈ K) :
    ∃ w : List (ι ⊕ κ), w.length = n ∧ ∃ y ∈ K,
      wordMap (Sum.elim f g) w y = x ∧ Adm (Sum.elim f g) V w y := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, x, hx, rfl, trivial⟩
  | succ n ih =>
    obtain ⟨a, z, hz, rfl, ha⟩ := exists_letter hK hgv hv hx
    obtain ⟨t, ht, y, hy, rfl, hadm⟩ := ih hz
    exact ⟨a :: t, by simp [ht], y, hy, rfl, ha, hadm⟩

/-! ### Counting letters -/

/-- The number of letters of `List.ofFn h` with a property is the number of positions
with that property. -/
theorem countP_ofFn (p : σ → Bool) :
    ∀ {N : ℕ} (h : Fin N → σ),
      (List.ofFn h).countP p = (Finset.univ.filter fun i => p (h i) = true).card
  | 0, h => by simp
  | N + 1, h => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p (fun i => h i.succ), Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ]
    ring

/-- The number of letters of a word with a property is the number of positions with that
property. -/
theorem countP_eq_card (p : σ → Bool) (w : List σ) :
    w.countP p = (Finset.univ.filter fun i : Fin w.length => p w[(i : ℕ)] = true).card := by
  have h := countP_ofFn p (fun i : Fin w.length => w[(i : ℕ)])
  rwa [List.ofFn_getElem] at h

/-! ### Blocks -/

/-- The word obtained by concatenating `M` blocks of length `ℓ`. -/
def blockWord {ℓ M : ℕ} (b : Fin M → Fin ℓ → σ) : List σ :=
  (List.ofFn fun i => List.ofFn (b i)).flatten

/-- Every word of length `N` is `List.ofFn h` for some `h : Fin N → σ`. -/
theorem exists_ofFn_eq {N : ℕ} (w : List σ) (hw : w.length = N) :
    ∃ h : Fin N → σ, List.ofFn h = w := by
  subst hw
  exact ⟨_, List.ofFn_getElem⟩

/-- Every word of length `M ℓ` is a concatenation of `M` blocks of length `ℓ`. -/
theorem exists_blockWord_eq {ℓ : ℕ} :
    ∀ (M : ℕ) (w : List σ), w.length = M * ℓ → ∃ b : Fin M → Fin ℓ → σ, blockWord b = w
  | 0, w, hw => ⟨Fin.elim0, by simp_all [blockWord]⟩
  | M + 1, w, hw => by
    obtain ⟨u, hu⟩ := exists_ofFn_eq (N := ℓ) (w.take ℓ) (by
      rw [List.length_take, hw]; exact Nat.min_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    obtain ⟨b, hb⟩ := exists_blockWord_eq M (w.drop ℓ) (by
      rw [List.length_drop, hw, Nat.succ_mul, Nat.add_sub_cancel])
    refine ⟨Fin.cons u b, ?_⟩
    simp only [blockWord, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons]
    rw [hu]
    change w.take ℓ ++ blockWord b = w
    rw [hb, List.take_append_drop]

/-- A word of `M` blocks of length `ℓ` has length `M ℓ`. -/
theorem length_blockWord {ℓ M : ℕ} (b : Fin M → Fin ℓ → σ) : (blockWord b).length = M * ℓ := by
  simp [blockWord, List.length_flatten, List.map_ofFn, List.sum_ofFn]

/-- The Lipschitz constant of a word of blocks is at most the product over its blocks. -/
theorem wordLip_blockWord_le (hF : ∀ a, RegularBranch α (F a)) {ℓ M : ℕ}
    (b : Fin M → Fin ℓ → σ) :
    intervalLip (wordMap F (blockWord b)) ≤ ∏ i, intervalLip (wordMap F (List.ofFn (b i))) := by
  refine (wordLip_flatten_le hF _).trans_eq ?_
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- Letters of a word of blocks are counted blockwise. -/
theorem countP_blockWord (p : σ → Bool) {ℓ M : ℕ} (b : Fin M → Fin ℓ → σ) :
    (blockWord b).countP p = ∑ i, (List.ofFn (b i)).countP p := by
  rw [blockWord, List.countP_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

end SmoothDimensionDrop.SparseCover
