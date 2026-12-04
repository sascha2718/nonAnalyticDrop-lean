module

public import SmoothDimensionDrop.RecordedStage

@[expose] public section

namespace SmoothDimensionDrop.IndexedCopies

open BlockGeometry RecordedStage

/-- The system of `seed` and the copies `g none` and `g (some c)`. -/
noncomputable def combine {C : Type*} (g : Option C → ℝ → ℝ) : Letter C → ℝ → ℝ
  | .old => seed
  | .reset => g none
  | .tag c => g (some c)

noncomputable def copies {C J : Type*} {r : ℝ} [Fintype J] (P : Model C J r) : Option C → ℝ → ℝ
  | none => P.raw .reset
  | some c => P.raw (.tag c)

/-- A sum over the letters splits into the original letter, the reset and the tags. -/
theorem sum_letter {E : Type*} [Fintype E] (φ : Letter E → ℝ) :
    ∑ i, φ i = φ .old + (φ .reset + ∑ e, φ (.tag e)) := by
  let e : Option (Option E) ≃ Letter E :=
    ⟨fun o => o.elim .old fun o => o.elim .reset .tag,
      fun | .old => none | .reset => some none | .tag c => some (some c),
      by rintro (_|_|_) <;> rfl, by rintro (_|_|_) <;> rfl⟩
  rw [← e.sum_comp]
  simp [Fintype.sum_option, e]

end SmoothDimensionDrop.IndexedCopies
