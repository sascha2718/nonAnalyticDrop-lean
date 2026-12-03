module

public import SmoothDimensionDrop.PerturbationLimit

@[expose] public section

/-! Diagonal choice of finite rounds. Each round may prescribe a new neighbourhood
after its perturbation has been chosen. The estimates leave every later round inside it. -/

namespace SmoothDimensionDrop.RoundInduction

open Filter Topology Set
open scoped ContDiff

/-- Choose the next stage with an arbitrarily small change. Half of every previous
budget is reserved for all future changes. -/
theorem choose_rounds {S : ℕ → Type*} (start : S 0) {γ : ℝ} (hγ : 0 < γ)
    (radius : (n : ℕ) → S n → ℝ) (hr : ∀ n s, 0 < radius n s)
    (step : (n : ℕ) → S n → S (n+1) → ℝ → Prop) (hstep : ∀ n s e, 0 < e → ∃ s', step n s s' e) :
    ∃ (s : (n : ℕ) → S n) (d : ℕ → ℝ), s 0 = start ∧ d 0 ≤ γ ∧
      ∀ n, 0 < d n ∧ 2*d n ≤ radius n (s n) ∧ d (n+1) ≤ d n / 2 ∧ step n (s n) (s (n+1)) (d n) := by
  choose next hnext using fun n s (e : {r : ℝ // 0 < r}) => hstep n s e e.2
  let A (n : ℕ) := S n × {r : ℝ // 0 < r}
  let advance (n : ℕ) (a : A n) : A (n+1) :=
    let y := next n a.1 a.2
    (y,⟨min ((a.2:ℝ)/2) (radius (n+1) y/2), lt_min (half_pos a.2.2) (half_pos (hr _ _))⟩)
  let init : A 0 := (start,⟨min γ (radius 0 start/2),lt_min hγ (half_pos (hr _ _))⟩)
  let path : (n : ℕ) → A n := Nat.rec (motive := A) init advance
  refine ⟨fun n => (path n).1,fun n => ((path n).2:ℝ),rfl,min_le_left _ _,?_⟩
  intro n
  refine ⟨(path n).2.2,?_,min_le_left _ _,hnext n _ _⟩
  cases n with
  | zero => linarith [show ((path 0).2 : ℝ) ≤ radius 0 (path 0).1 / 2 from min_le_right _ _]
  | succ n => linarith [show ((path (n+1)).2 : ℝ) ≤ radius (n+1) (path (n+1)).1 / 2 from min_le_right _ _]

theorem distance_to_stage {a e : ℕ → ℝ} (hhalf : ∀ n, e (n+1) ≤ e n / 2)
    (hstep : ∀ n, |a (n+1)-a n| ≤ e n) (n k : ℕ) (hnk : n ≤ k) :
    |a k-a n| ≤ 2*e n - 2*e k := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    exact (abs_sub_le _ (a k) _).trans (by linarith [hstep k,hhalf k])

theorem summable_budgets {d : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ d n) (hhalf : ∀ n, d (n+1) ≤ d n/2) :
    Summable d := by
  have h (n : ℕ) : d n ≤ d 0 * (1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [hhalf n]
  exact Summable.of_nonneg_of_le h₀ h ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_left (d 0))

/-- Successive changes small in C^(n+2) yield a smooth limit and pointwise C¹
convergence, irrespective of the number of clopen cutoffs used in round n. -/
theorem smooth_limit {G : ℕ → ℝ → ℝ} (hG : ∀ n, ContDiff ℝ ∞ (G n)) {d : ℕ → ℝ}
    (hd : Summable d) (hbound : ∀ n k, k ≤ n+2 → ∀ x,
      |iteratedDeriv k (fun y => G (n+1) y - G n y) x| ≤ d n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n => deriv (G n) x) atTop (𝓝 (deriv g x)) := by
  let P := fun n x => G (n+1) x - G n x
  let H := fun x => ∑' n, P n x
  obtain ⟨hc,hval,hder⟩ := Cutoffs.smooth_series (P := P) (fun n => (hG _).sub (hG _)) hd hbound
  refine ⟨G 0 + H,(hG 0).add hc,?_⟩
  intro x
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, P j x = G n x - G 0 x := Finset.sum_range_sub (fun k => G k x) n
  have hdP (n : ℕ) : deriv (P n) x = deriv (G (n+1)) x - deriv (G n) x :=
    deriv_fun_sub ((hG _).differentiable (by simp) _) ((hG _).differentiable (by simp) _)
  have hdsum (n : ℕ) : ∑ j ∈ Finset.range n, deriv (P j) x = deriv (G n) x - deriv (G 0) x := by
    simp only [hdP]; exact Finset.sum_range_sub (fun k => deriv (G k) x) n
  have sum_cancel (a b : ℝ) : a + (b-a) = b := by ring
  constructor
  · simpa only [hsum,sum_cancel,Pi.add_apply] using (hval.tendsto_at x).const_add (G 0 x)
  · rw [deriv_add ((hG _).differentiable (by simp) _) (hc.differentiable (by simp) _)]
    simpa only [hdsum,sum_cancel] using (hder.tendsto_at x).const_add (deriv (G 0) x)

end SmoothDimensionDrop.RoundInduction
