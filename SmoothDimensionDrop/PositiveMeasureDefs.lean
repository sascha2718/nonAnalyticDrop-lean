module

public import SmoothDimensionDrop.Defs

@[expose] public section

/-! Shared vocabulary for the proof that a self-conformal attractor with positive Hausdorff
measure in its dimension and no exact overlaps has no dimension drop
(Angelevska, Käenmäki and Troscheit, Theorem 4.3, on the line): the packing property and close
pairs of words. -/

namespace SmoothDimensionDrop.PositiveMeasure


variable {ι : Type*}

/-- The packing property at the exponent `t`: disjoint cylinders of size at least `lam`
inside a ball of radius `R` number at most `C (R / lam)^t`. -/
def Packing (f : ι → ℝ → ℝ) (K : Set ℝ) (t C : ℝ) : Prop :=
  ∀ (S : Finset (List ι)) (x R lam : ℝ), 0 < lam → 0 < R →
    (∀ W ∈ S, lam ≤ intervalLip (wordMap f W)) →
    (∀ W ∈ S, wordMap f W '' K ⊆ Metric.closedBall x R) →
    (S : Set (List ι)).PairwiseDisjoint (fun W => wordMap f W '' K) →
    (S.card : ℝ) * lam ^ t ≤ C * R ^ t

/-- Two word maps are `η`-close in `C¹` relative to the size of the first. -/
def Close (f : ι → ℝ → ℝ) (η : ℝ) (u w : List ι) : Prop :=
  ∀ x ∈ I, |wordMap f u x - wordMap f w x| ≤ η * intervalLip (wordMap f u) ∧
    |derivWithin (wordMap f u) I x - derivWithin (wordMap f w) I x| ≤
      η * intervalLip (wordMap f u)

end SmoothDimensionDrop.PositiveMeasure
