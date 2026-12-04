module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Short-range distortion of word maps on `I`, used by the chain argument. -/

namespace SmoothDimensionDrop.NearIdentityChains

open IntervalGeometry

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- Hölder distortion is close to one on short intervals, uniformly over all words. -/
theorem exists_short_distortion [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ℓmax : ℝ, 0 < ℓmax ∧ ℓmax ≤ 1 ∧ ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ ℓmax →
      |derivWithin (wordMap f V) I x| ≤ (1 + κ) * |derivWithin (wordMap f V) I y| := by
  obtain ⟨CH, -, hCH⟩ := word_distortion_modulus hα hf
  have hcont : ContinuousAt (fun δ : ℝ => Real.exp (CH * δ ^ α)) 0 :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually_lt continuousAt_const (by simp [Real.zero_rpow hα.ne', hκ] :
      Real.exp (CH * 0 ^ α) < 1 + κ))
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun V x hx y hy hxy =>
    (hCH V x hx y hy).trans (mul_le_mul_of_nonneg_right (hball ?_).le (abs_nonneg _))⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  linarith [min_le_left (ε / 2) 1]

end SmoothDimensionDrop.NearIdentityChains
