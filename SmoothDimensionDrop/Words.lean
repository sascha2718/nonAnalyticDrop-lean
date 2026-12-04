module

public import SmoothDimensionDrop.Defs

@[expose] public section

/-! The common prefix of two words, the composition rules of word maps, word maps of a
subalphabet, and invariance of a set under word maps. -/

namespace SmoothDimensionDrop

open Set

namespace Words

/-- Two words split as a common prefix followed by two words that do not begin with the
same letter. -/
theorem exists_common_prefix {α : Type*} (u v : List α) :
    ∃ p u₁ v₁ : List α, u = p ++ u₁ ∧ v = p ++ v₁ ∧
      ∀ i j u₂ v₂, u₁ = i :: u₂ → v₁ = j :: v₂ → i ≠ j := by
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, fun _ _ _ _ h _ => nomatch h⟩
  | cons i u ih =>
    cases v with
    | nil => exact ⟨[], i :: u, [], rfl, rfl, fun _ _ _ _ _ h => nomatch h⟩
    | cons j v =>
      by_cases hij : i = j
      · subst hij
        obtain ⟨p, u₁, v₁, hu, hv, h⟩ := ih v
        exact ⟨i :: p, u₁, v₁, by simp [hu], by simp [hv], h⟩
      · exact ⟨[], i :: u, j :: v, rfl, rfl, fun _ _ _ _ h1 h2 => by cases h1; cases h2; exact hij⟩

end Words

variable {ι : Type*} {f : ι → ℝ → ℝ}

@[simp] theorem wordMap_nil : wordMap f [] = id := rfl

@[simp] theorem wordMap_cons (i : ι) (w : List ι) :
    wordMap f (i :: w) = f i ∘ wordMap f w := rfl

/-- Composing with the left inclusion of the alphabet does not change word maps. -/
theorem wordMap_map_inl {κ : Type*} (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) (u : List ι) :
    wordMap (Sum.elim f g) (u.map Sum.inl) = wordMap f u := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih]

theorem wordMap_append (u v : List ι) :
    wordMap f (u ++ v) = wordMap f u ∘ wordMap f v := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, wordMap_cons, ih]; rfl

/-- Word maps of self-maps of a set are self-maps of the set. -/
theorem mapsTo_wordMap {s : Set ℝ} (hf : ∀ i, MapsTo (f i) s s) (w : List ι) :
    MapsTo (wordMap f w) s s := by
  induction w with
  | nil => exact mapsTo_id s
  | cons i w ih => exact (hf i).comp ih

end SmoothDimensionDrop
