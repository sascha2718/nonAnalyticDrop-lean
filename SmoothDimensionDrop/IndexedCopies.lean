module

public import SmoothDimensionDrop.RecordedStage

@[expose] public section

namespace SmoothDimensionDrop.IndexedCopies

open Set BlockGeometry RecordedStage

def combine {O C : Type*} (f : O → ℝ → ℝ) (g : Option C → ℝ → ℝ) : Letter O C → ℝ → ℝ
  | .old i => f i
  | .reset => g none
  | .tag c => g (some c)

noncomputable def copies {O C J : Type*} [Fintype J] (P : Model O C J) : Option C → ℝ → ℝ
  | none => P.raw .reset
  | some c => P.raw (.tag c)

theorem raw_eq {O C J : Type*} [Fintype J] (P : Model O C J) :
    combine P.original (copies P) = P.raw := by funext a; cases a <;> rfl

def fullEquiv (O C : Type*) : Letter O C ≃ O ⊕ Option C where
  toFun
    | .old i => Sum.inl i
    | .reset => Sum.inr none
    | .tag c => Sum.inr (some c)
  invFun
    | .inl i => .old i
    | .inr none => .reset
    | .inr (some c) => .tag c
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with _ | (_|_) <;> rfl

theorem word_relabel {A B : Type*} {f : A → ℝ → ℝ} {g : B → ℝ → ℝ} (e : B → A)
    (he : ∀ i, g i = f (e i)) (w : List B) : wordMap g w = wordMap f (w.map e) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih,he]

theorem relabel {A B : Type*} {f : A → ℝ → ℝ} {g : B → ℝ → ℝ} (e : B ≃ A)
    (he : ∀ i, g i = f (e i)) {K : Set ℝ} (hK : IsAttractor f K) :
    IsAttractor g K ∧ (¬ HasExactOverlap f K → ¬ HasExactOverlap g K) := by
  constructor
  · refine ⟨hK.nonempty,hK.isCompact,hK.subset_I,?_⟩
    rw [show (⋃ i, g i '' K) = ⋃ j, f j '' K from ?_]
    · exact hK.eq_iUnion
    · ext x
      simp only [mem_iUnion,he]
      exact (e.surjective.exists (p := fun i => x ∈ f i '' K)).symm
  · rintro H ⟨w,v,hw,h⟩
    apply H
    refine ⟨_,_,fun hc => hw (List.map_injective_iff.mpr e.injective hc),?_⟩
    simpa only [word_relabel e he] using h

end SmoothDimensionDrop.IndexedCopies
