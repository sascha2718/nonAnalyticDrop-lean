module

public import Solution.Definitions
public import SmoothDimensionDrop.Defs

@[expose] public section

open scoped ENNReal NNReal

namespace Solution

/-! These equalities keep the independently readable Challenge vocabulary
definitionally identical to the proof library. -/

theorem I_eq : Challenge.I = SmoothDimensionDrop.I := rfl

theorem wordMap_eq {ι : Type*} (f : ι → ℝ → ℝ) :
    Challenge.wordMap f = SmoothDimensionDrop.wordMap f := rfl

theorem isAttractor_eq {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) :
    Challenge.IsAttractor f K = SmoothDimensionDrop.IsAttractor f K := rfl

theorem hasExactOverlap_eq {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) :
    Challenge.HasExactOverlap f K = SmoothDimensionDrop.HasExactOverlap f K := rfl

theorem intervalLip_eq : Challenge.intervalLip = SmoothDimensionDrop.intervalLip := rfl

theorem intervalPressure_eq {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (t p : ℝ) :
    Challenge.IntervalPressure f t p = SmoothDimensionDrop.IntervalPressure f t p := rfl

theorem regularBranch_eq : Challenge.RegularBranch = SmoothDimensionDrop.RegularBranch := rfl

theorem strongSeparation_eq {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) :
    Challenge.StrongSeparation f K = SmoothDimensionDrop.StrongSeparation f K := rfl

end Solution
