module

public import SmoothDimensionDrop.RoundInduction
public import SmoothDimensionDrop.CoordinateTransport

@[expose] public section

namespace SmoothDimensionDrop.SmoothRounds

open Set Filter Topology
open scoped ContDiff

/-- C² control of the stages follows from the same summable budgets as smooth
convergence. In particular this controls the derivative modulus independently
of which cutoff functions were chosen. -/
theorem controlled_limit {G : ℕ → ℝ → ℝ} (hG : ∀ n, ContDiff ℝ ∞ (G n))
    {a r α : ℝ} (hα : α ≤ 1) (hinit : G 0 = fun x => r*x+a) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hhalf : ∀ n, d (n+1) ≤ d n/2)
    (hbound : ∀ n k, k ≤ n+2 → ∀ x, |iteratedDeriv k (fun y => G (n+1) y-G n y) x| ≤ d n) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) ∧
      (∀ x ∈ I, Tendsto (fun n => derivWithin (G n) I x) atTop (𝓝 (derivWithin g I x))) ∧
      (∀ n x, x ∈ I → |g x-G n x| ≤ 2*d n ∧ |derivWithin g I x-derivWithin (G n) I x| ≤ 2*d n) ∧
      (∀ n x, x ∈ I → |derivWithin (G n) I x-r| ≤ 2*d 0) ∧
      (∀ n x, x ∈ I → ∀ y ∈ I, |derivWithin (G n) I x-derivWithin (G n) I y| ≤ 2*d 0*|x-y|^α) := by
  have hder {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : x ∈ I) :
      derivWithin f I x = deriv f x := (hf.differentiable (by simp) x).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) _ hx)
  have h₁ (n k : ℕ) (hk : k ≤ 2) (x : ℝ) :
      |iteratedDeriv k (G (n+1)) x - iteratedDeriv k (G n) x| ≤ d n := by
    rw [← iteratedDeriv_fun_sub ((hG _).of_le (by simp)).contDiffAt ((hG _).of_le (by simp)).contDiffAt]
    exact hbound n k (by omega) x
  have htelescope (k : ℕ) (hk : k ≤ 2) (x : ℝ) (i n : ℕ) (hin : i ≤ n) :
      |iteratedDeriv k (G n) x - iteratedDeriv k (G i) x| ≤ 2*d i :=
    (RoundInduction.distance_to_stage (a := fun j => iteratedDeriv k (G j) x) hhalf (fun j => h₁ j k hk x) i n hin).trans (show 2*d i - 2*d n ≤ 2*d i by linarith [hd n])
  obtain ⟨g,hg,hh⟩ := RoundInduction.smooth_limit hG (RoundInduction.summable_budgets hd hhalf) hbound
  have hbase : deriv (G 0) = fun _ => r := by rw [hinit]; ext x; simp
  refine ⟨g,hg,fun x => (hh x).1,fun x hx => ?_,?_,?_,?_⟩
  · simpa only [hder hg hx,hder (hG _) hx] using (hh x).2
  · intro n x hx
    constructor
    · exact le_of_tendsto (((hh x).1.sub_const (G n x)).abs)
        ((eventually_ge_atTop n).mono fun k hk => by simpa using htelescope 0 (by decide) x n k hk)
    · rw [hder hg hx,hder (hG _) hx]
      exact le_of_tendsto (((hh x).2.sub_const (deriv (G n) x)).abs)
        ((eventually_ge_atTop n).mono fun k hk => by simpa [iteratedDeriv_one] using htelescope 1 (by decide) x n k hk)
  · intro n x hx
    simpa only [hder (hG _) hx,iteratedDeriv_one,hbase] using htelescope 1 (by decide) x 0 n (Nat.zero_le _)
  · intro n x hx y hy
    rw [hder (hG _) hx,hder (hG _) hy]
    have hs (p : ℝ) : |deriv (deriv (G n)) p| ≤ 2*d 0 := by
      simpa [iteratedDeriv_succ,iteratedDeriv_one,hbase] using htelescope 2 (by decide) p 0 n (Nat.zero_le _)
    have hreg : Differentiable ℝ (deriv (G n)) := (contDiff_infty_iff_deriv.mp (hG n)).2.differentiable (by simp)
    have HL := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (G n))
      (fun z (_ : z ∈ I) => hreg z) (fun z _ => hs z) (convex_Icc 0 1) hy hx
    have hunit : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    exact HL.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hunit hα) (by linarith [hd 0]))

end SmoothDimensionDrop.SmoothRounds
