module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Words for the covering argument of Lemma 3.1: codings of points of the attractor, and words
cut into blocks. -/

namespace SmoothDimensionDrop.SparseCover

open Set IntervalGeometry

variable {ι κ σ : Type*} {F : σ → ℝ → ℝ}

/-! ### Codings -/

/-- Every point `x` of `K` has codings `x = f_w(y)`, `y ∈ K`, of every length in which every
letter `inr j` is applied at a point of `V`; the letter at position `i` is applied at
`f_{w_{>i}}(y)`. By the decomposition (3.3), a letter `inr j` applied outside `V` acts as `f_v`
and is replaced by the first letter of `v`. -/
theorem exists_coding {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {V K : Set ℝ} {v : List ι}
    (hK : IsAttractor (Sum.elim f g) K) (hgv : ∀ j, ∀ x ∈ I, x ∉ V → g j x = wordMap f v x)
    (hv : v ≠ []) (n : ℕ) {x : ℝ} (hx : x ∈ K) :
    ∃ w : List (ι ⊕ κ), w.length = n ∧ ∃ y ∈ K, wordMap (Sum.elim f g) w y = x ∧
      ∀ i (hi : i < w.length), w[i].isRight → wordMap (Sum.elim f g) (w.drop (i + 1)) y ∈ V := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, x, hx, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨a, z, hz, rfl, ha⟩ : ∃ a z, z ∈ K ∧ Sum.elim f g a z = x ∧ (a.isRight → z ∈ V) := by
      rw [hK.eq_iUnion] at hx
      obtain ⟨a | j, z, hz, rfl⟩ := mem_iUnion.1 hx
      · exact ⟨Sum.inl a, z, hz, rfl, by simp⟩
      by_cases hzV : z ∈ V
      · exact ⟨Sum.inr j, z, hz, rfl, fun _ => hzV⟩
      obtain ⟨i, v', rfl⟩ := List.exists_cons_of_ne_nil hv
      refine ⟨Sum.inl i, _, hK.wordMap_mem (v'.map Sum.inl) hz, ?_, by simp⟩
      simp [wordMap_map_inl, hgv j z (hK.subset_I hz) hzV]
    obtain ⟨t, ht, y, hy, rfl, hadm⟩ := ih hz
    refine ⟨a :: t, by simp [ht], y, hy, rfl, ?_⟩
    rintro (_ | i) hi hr
    · simpa using ha hr
    · simpa using hadm i (by simpa using hi) (by simpa using hr)

/-! ### Blocks -/

/-- The word obtained by concatenating `M` blocks of length `ℓ`. -/
def blockWord {ℓ M : ℕ} (b : Fin M → Fin ℓ → σ) : List σ :=
  (List.ofFn fun i => List.ofFn (b i)).flatten

/-- The Lipschitz constant of a word of blocks is at most the product over its blocks. -/
theorem wordLip_blockWord_le (hF : ∀ a, C1Branch (F a)) {ℓ : ℕ} :
    ∀ {M : ℕ} (b : Fin M → Fin ℓ → σ),
      intervalLip (wordMap F (blockWord b)) ≤ ∏ i, intervalLip (wordMap F (List.ofFn (b i)))
  | 0, b => intervalLip_le fun x _ y _ => by simp [blockWord]
  | M + 1, b => by
    rw [blockWord, List.ofFn_succ, List.flatten_cons, Fin.prod_univ_succ]
    exact (intervalLip_append_le hF _ (blockWord fun i => b i.succ)).trans
      (mul_le_mul_of_nonneg_left (wordLip_blockWord_le hF _) (intervalLip_nonneg _))

end SmoothDimensionDrop.SparseCover
