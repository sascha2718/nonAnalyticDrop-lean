module

public import SmoothDimensionDrop.Limit

@[expose] public section

/-! The uniform interval C¹ neighbourhood used in perturbing finite stages. -/

namespace SmoothDimensionDrop.Stages

open Filter Set Topology MeasureTheory
open scoped ENNReal

/-- Supremum bounds on both the functions and their derivatives on I. -/
def Within {ι : Type*} (g h : ι → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ i x, x ∈ I → |g i x - h i x| ≤ δ ∧ |derivWithin (g i) I x - derivWithin (h i) I x| ≤ δ

end SmoothDimensionDrop.Stages
