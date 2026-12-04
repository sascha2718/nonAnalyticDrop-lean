module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace SmoothDimensionDrop.Cutoffs

open Filter
open scoped ContDiff

/-- Summable `C^(n+1)` bounds make the sum smooth and give uniform convergence of the
partial sums and of their derivatives. -/
theorem smooth_series {P : ℕ → ℝ → ℝ} (hs : ∀ n, ContDiff ℝ ∞ (P n)) {e : ℕ → ℝ}
    (he : Summable e) (hP : ∀ n k, k ≤ n+1 → ∀ x, |iteratedDeriv k (P n) x| ≤ e n) :
    let F := fun x => ∑' n, P n x
    ContDiff ℝ ∞ F ∧
    TendstoUniformly (fun n x => ∑ j ∈ Finset.range n, P j x) F atTop ∧
    TendstoUniformly (fun n x => ∑ j ∈ Finset.range n, deriv (P j) x) (deriv F) atTop := by
  let F := fun x => ∑' n, P n x
  have hsm : ContDiff ℝ ∞ F := by
    refine contDiff_tsum_of_eventually (N := ⊤) (v := fun _ => e) hs (fun _ _ => he) fun k _ => ?_
    rw [Nat.cofinite_eq_atTop,eventually_atTop]
    exact ⟨k,fun n hn x => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]; exact hP n k (by omega) x⟩
  have h₀ : ∀ n x, ‖P n x‖ ≤ e n := fun n x => by simpa using hP n 0 (by omega) x
  have h₁ : ∀ n x, ‖deriv (P n) x‖ ≤ e n := fun n x => by simpa using hP n 1 (by omega) x
  have hder : deriv F = fun x => ∑' n, deriv (P n) x := funext fun x =>
    deriv_tsum_apply he (fun n => (hs n).differentiable (by simp)) h₁
      (show Summable fun n => P n 0 from Summable.of_norm_bounded he (fun n => h₀ n 0)) x
  exact ⟨hsm,tendstoUniformly_tsum_nat he h₀,hder ▸ tendstoUniformly_tsum_nat he h₁⟩

end SmoothDimensionDrop.Cutoffs
