module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! A smooth bump: supported in `[y - r, y + r]`, nonzero at `y`, with small derivatives. -/

namespace SmoothDimensionDrop

open scoped ContDiff

/-- A smooth function vanishing outside `[y - r, y + r]` and nonzero at `y`, whose derivatives
up to order `k` are bounded by `ε`. -/
theorem exists_bump {y r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (k : ℕ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ z, r < |z - y| → β z = 0) ∧ β y ≠ 0 ∧
      ∀ i ≤ k, ∀ z, |iteratedDeriv i β z| ≤ ε := by
  obtain ⟨φ, hφs, hφc, hφ, -, hφy⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Metric.closedBall_mem_nhds y hr)
  obtain ⟨M, hM0, hM⟩ := hφc.exists_bound_iteratedFDeriv hφ k
  refine ⟨fun z => ε / (M + 1) * φ z, contDiff_const.mul hφ,
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport fun h => hz.not_ge (hφs h)],
    by simp only [hφy, mul_one]; positivity, fun i hi z => ?_⟩
  have h := hM i hi z
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by positivity)]
  calc ε / (M + 1) * |iteratedDeriv i φ z| ≤ ε / (M + 1) * (M + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

end SmoothDimensionDrop
