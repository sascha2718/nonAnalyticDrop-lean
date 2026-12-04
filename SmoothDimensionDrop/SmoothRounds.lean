module

public import SmoothDimensionDrop.Cutoffs
public import SmoothDimensionDrop.Defs
public import SmoothDimensionDrop.RoundInduction

@[expose] public section

namespace SmoothDimensionDrop.SmoothRounds

open Filter Topology
open scoped ContDiff

/-- Successive changes bounded by `d n` in `C^(n+1)`, with `d (n+1) ≤ d n/2`, converge to
a smooth limit which lies within `2 d n` of the `n`-th stage in `C¹` on `I`. -/
theorem controlled_limit {G : ℕ → ℝ → ℝ} (hG : ∀ n, ContDiff ℝ ∞ (G n)) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hhalf : ∀ n, d (n+1) ≤ d n/2)
    (hbound : ∀ n k, k ≤ n+1 → ∀ x, |iteratedDeriv k (fun y => G (n+1) y-G n y) x| ≤ d n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) ∧
      ∀ n x, x ∈ I → |g x-G n x| ≤ 2*d n ∧ |derivWithin g I x-derivWithin (G n) I x| ≤ 2*d n := by
  have hdiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) := hf.differentiable (by simp)
  let P := fun n x => G (n+1) x-G n x
  obtain ⟨hc,hval,hdP⟩ := Cutoffs.smooth_series (P := P) (fun n => (hG _).sub (hG _))
    (RoundInduction.summable_budgets hd hhalf) hbound
  let g := G 0+fun x => ∑' n, P n x
  have hg : ContDiff ℝ ∞ g := (hG 0).add hc
  have hdP' (n : ℕ) (x : ℝ) :
      deriv (fun y => G (n+1) y-G n y) x = deriv (G (n+1)) x-deriv (G n) x :=
    deriv_fun_sub (hdiff (hG _) x) (hdiff (hG _) x)
  have hlim (x : ℝ) : Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    have h (n : ℕ) : ∑ j ∈ Finset.range n, P j x = G n x-G 0 x :=
      Finset.sum_range_sub (fun k => G k x) n
    simpa [g,h] using (hval.tendsto_at x).const_add (G 0 x)
  have hdlim (x : ℝ) : Tendsto (fun n => deriv (G n) x) atTop (𝓝 (deriv g x)) := by
    have h (n : ℕ) : ∑ j ∈ Finset.range n, deriv (P j) x = deriv (G n) x-deriv (G 0) x := by
      simp only [P,hdP']; exact Finset.sum_range_sub (fun k => deriv (G k) x) n
    rw [show deriv g x = _ from deriv_add (hdiff (hG 0) x) (hdiff hc x)]
    simpa [h] using (hdP.tendsto_at x).const_add (deriv (G 0) x)
  have htel {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) (hstep : ∀ j, |a (j+1)-a j| ≤ d j)
      (n : ℕ) : |L-a n| ≤ 2*d n := by
    have h (k : ℕ) (hk : n ≤ k) : |a k-a n| ≤ 2*d n-2*d k := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k _ ih => exact (abs_sub_le _ (a k) _).trans (by linarith [hstep k,hhalf k])
    exact le_of_tendsto (ha.sub_const _).abs
      ((eventually_ge_atTop n).mono fun k hk => (h k hk).trans (by linarith [hd k]))
  refine ⟨g,hg,hlim,fun n x hx =>
    ⟨htel (hlim x) (fun j => by simpa using hbound j 0 (by omega) x) n,?_⟩⟩
  rw [(hdiff hg x).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
    (hdiff (hG n) x).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact htel (hdlim x) (fun j => by simpa [hdP'] using hbound j 1 (by omega) x) n

end SmoothDimensionDrop.SmoothRounds
