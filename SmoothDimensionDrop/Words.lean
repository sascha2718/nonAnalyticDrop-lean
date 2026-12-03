module

public import SmoothDimensionDrop.Vocab

@[expose] public section

/-! The mean value theorem on the line, the common prefix of two words and the composition rules
of word maps. -/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace Words

/-- Mean value theorem on the line: a difference `g x - g y` of a differentiable function
equals `g'(ξ) (x - y)` for some `ξ`. -/
theorem exists_sub_eq_deriv_mul {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x y : ℝ) :
    ∃ ξ, g x - g y = deriv g ξ * (x - y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨ξ, -, hξ⟩ :=
      exists_deriv_eq_slope g h hg.continuous.continuousOn hg.differentiableOn
    refine ⟨ξ, ?_⟩
    rw [hξ, div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 h.ne')]
    ring
  · exact ⟨x, by ring⟩
  · obtain ⟨ξ, -, hξ⟩ :=
      exists_deriv_eq_slope g h hg.continuous.continuousOn hg.differentiableOn
    exact ⟨ξ, by rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]⟩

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
      · refine ⟨[], i :: u, j :: v, rfl, rfl, ?_⟩
        rintro i' j' u₂ v₂ h1 h2
        simp only [List.cons.injEq] at h1 h2
        rw [← h1.1, ← h2.1]
        exact hij

end Words

variable {ι : Type*} {f : ι → ℝ → ℝ}

@[simp] theorem wordMap_nil : wordMap f [] = id := rfl

@[simp] theorem wordMap_cons (i : ι) (w : List ι) :
    wordMap f (i :: w) = f i ∘ wordMap f w := rfl

theorem wordMap_append (u v : List ι) :
    wordMap f (u ++ v) = wordMap f u ∘ wordMap f v := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, wordMap_cons, ih]; rfl

end SmoothDimensionDrop
