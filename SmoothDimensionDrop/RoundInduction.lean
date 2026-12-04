module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Diagonal choice of finite rounds. Each round may prescribe a new neighbourhood
after its perturbation has been chosen. The estimates leave every later round inside it. -/

namespace SmoothDimensionDrop.RoundInduction

/-- Choose the next stage with an arbitrarily small change. Half of every previous
budget is reserved for all future changes. -/
theorem choose_rounds {S : Type*} (start : S) (radius : ℕ → S → ℝ) (hr : ∀ n s, 0 < radius n s)
    (step : ℕ → S → S → ℝ → Prop) (hstep : ∀ n s e, 0 < e → ∃ s', step n s s' e) :
    ∃ (s : ℕ → S) (d : ℕ → ℝ), s 0 = start ∧
      ∀ n, 0 < d n ∧ 2*d n ≤ radius n (s n) ∧ d (n+1) ≤ d n / 2 ∧ step n (s n) (s (n+1)) (d n) := by
  choose next hnext using fun n s (e : {r : ℝ // 0 < r}) => hstep n s e e.2
  let advance (n : ℕ) (a : S × {r : ℝ // 0 < r}) : S × {r : ℝ // 0 < r} :=
    let y := next n a.1 a.2
    (y,⟨min ((a.2:ℝ)/2) (radius (n+1) y/2), lt_min (half_pos a.2.2) (half_pos (hr _ _))⟩)
  let path (n : ℕ) : S × {r : ℝ // 0 < r} := Nat.rec (start,⟨_,half_pos (hr 0 start)⟩) advance n
  refine ⟨fun n => (path n).1,fun n => ((path n).2:ℝ),rfl,fun n => ⟨(path n).2.2,?_,
    min_le_left _ _,hnext n _ _⟩⟩
  cases n with
  | zero => exact (mul_div_cancel₀ _ two_ne_zero).le
  | succ n =>
    linarith [show ((path (n+1)).2 : ℝ) ≤ radius (n+1) (path (n+1)).1 / 2 from min_le_right _ _]

theorem summable_budgets {d : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ d n) (hhalf : ∀ n, d (n+1) ≤ d n/2) :
    Summable d := by
  have h (n : ℕ) : d n ≤ d 0 * (1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [hhalf n]
  exact Summable.of_nonneg_of_le h₀ h ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_left (d 0))

end SmoothDimensionDrop.RoundInduction
