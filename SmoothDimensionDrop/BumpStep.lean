module

public import SmoothDimensionDrop.BumpDefs
public import SmoothDimensionDrop.Bump
public import SmoothDimensionDrop.BumpStepCore

@[expose] public section

/-! One step of the bump construction of Section 3.1 and its stability. -/

namespace SmoothDimensionDrop.Bumps

open Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K' : Set ℝ}

/-- There is a threshold below which every admissible perturbation of the copies of `f_v`
gives regular branches, a separating bump can be added for every pair of distinct words,
and separations and non-return conditions are stable. -/
theorem exists_threshold (hα : 0 < α) (hα₁ : α ≤ 1) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K') (hsep : StrongSeparation f K') (hinf : K'.Infinite)
    {v : List ι} (hv : v ≠ []) (m : ℕ) :
    ∃ δs : ℝ, 0 < δs ∧
      (∀ b : Fin m → ℝ → ℝ, Adm δs b → ∀ j, RegularBranch α (fun x => wordMap f v x + b j x)) ∧
      StepProperty f v m K' δs ∧ StabProperty f v m δs := by
  obtain ⟨δs, c', V, hS⟩ := BumpStepUniform.exists_setup hα hα₁ hf hK hsep hv m
  exact ⟨δs, hS.pos, hS.regular, BumpStepCore.step hS hinf, BumpStepStab.stab hS⟩

end SmoothDimensionDrop.Bumps
