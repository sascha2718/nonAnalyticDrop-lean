module

public import SmoothDimensionDrop.IndexedCopies
public import SmoothDimensionDrop.PerturbationLimit
public import SmoothDimensionDrop.SmoothRounds

@[expose] public section

namespace SmoothDimensionDrop.NormalizedLimit

open Set Filter Topology
open scoped ContDiff
open BlockGeometry IndexedCopies

/-- The limit of the selected finite models: smooth copies `g` such that `combine g` is
regular and `2 d n`-close to the `n`-th model, with an attractor on which every copy has
derivative `r`. -/
theorem of_rounds {C : Type*} [Fintype C] {r : ℝ} (G : ℕ → Option C → ℝ → ℝ) (d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hhalf : ∀ n, d (n+1) ≤ d n/2) (hsmall : 2*d 0 < r) (hcont : r+2*d 0 < 1)
    (hinit : ∀ i x, x ∈ I → derivWithin (G 0 i) I x = r) (hs : ∀ n i, ContDiff ℝ ∞ (G n i))
    (hinc : ∀ n i k, k ≤ n+1 → ∀ x, |iteratedDeriv k (fun y => G (n+1) i y-G n i y) x| ≤ d n)
    (hm : ∀ n i, MapsTo (G n i) I I)
    (S : ℕ → Set ℝ) (hS : ∀ n, IsAttractor (combine (G n)) (S n))
    (hflat : ∀ n i x, x ∈ S n → derivWithin (G n i) I x = r) :
    ∃ (g : Option C → ℝ → ℝ) (K : Set ℝ), (∀ i, RegularBranch 1 (combine g i)) ∧
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ IsAttractor (combine g) K ∧
      (∀ n, DimensionStability.Within (combine g) (combine (G n)) (2*d n)) ∧
      ∀ i, ∀ x ∈ K, derivWithin (g i) I x = r := by
  choose g hgs hval hnear using fun i => SmoothRounds.controlled_limit (fun n => hs n i) hd hhalf
    (fun n => hinc n i)
  have hreg (i : Letter C) : RegularBranch 1 (combine g i) := by
    have hg (j : Option C) : RegularBranch 1 (g j) := by
      have hgd (x : ℝ) (hx : x ∈ I) := abs_le.mp (hinit j x hx ▸ (hnear j 0 x hx).2)
      have hcd : ContDiffOn ℝ 1 (g j) I := (hgs j).contDiffOn.of_le (by simp)
      refine ⟨fun x hx => isClosed_Icc.mem_of_tendsto (hval j x) (.of_forall fun n => hm n j hx),
        hcd, fun x hx => ne_of_gt (by linarith [hgd x hx]),
        (IntervalGeometry.intervalLip_le_of_deriv hcd fun x hx => abs_le.mpr
          ⟨by linarith [hgd x hx], by linarith [hgd x hx]⟩).trans_lt hcont,
        by simpa using IntervalGeometry.exists_derivWithin_lipschitz (hgs j)⟩
    rcases i with _ | _ | c
    exacts [RecordedStage.seed_regular,hg none,hg (some c)]
  obtain ⟨K,hK⟩ := IntervalGeometry.exists_attractor hreg
  have near (n : ℕ) : DimensionStability.Within (combine g) (combine (G n)) (2*d n) := by
    rintro (_|_|c) x hx
    exacts [by simp [combine,hd n],hnear none n x hx,hnear (some c) n x hx]
  have hdlim : Tendsto (fun n => 2*d n) atTop (𝓝 0) := by
    simpa using ((RoundInduction.summable_budgets hd hhalf).tendsto_atTop_zero.const_mul 2)
  exact ⟨g,K,hreg,hgs,hK,near,fun j => PerturbationLimit.derivative_on_limit hreg hK hS hdlim near
    ((hgs j).contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
    (fun n x hx => (hnear j n x hx).2) (fun n => hflat n j)⟩

end SmoothDimensionDrop.NormalizedLimit
