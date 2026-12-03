module

public import SmoothDimensionDrop.Vocab

@[expose] public section

/-!
# The bump profile and the bumps

Smoothness, support and bounds of `ψ` and of the bump functions `a ψ((x - q) / r)`.
-/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

theorem psi_contDiff : ContDiff ℝ ∞ psi := by
  unfold psi
  fun_prop

theorem psi_zero : psi 0 = 1 := by
  have h : expNegInvGlue 1 = Real.exp (-1) := by simp [expNegInvGlue]
  simp only [psi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, h,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem psi_nonneg (t : ℝ) : 0 ≤ psi t :=
  mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)

theorem psi_le_one (t : ℝ) : psi t ≤ 1 := by
  rcases le_or_gt (1 - t ^ 2) 0 with h | h
  · simp [psi, expNegInvGlue.zero_of_nonpos h]
  · have hle : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hinv : 1 ≤ (1 - t ^ 2)⁻¹ := (one_le_inv₀ h).2 hle
    have hglue : expNegInvGlue (1 - t ^ 2) = Real.exp (-(1 - t ^ 2)⁻¹) := by
      simp [expNegInvGlue, not_le.2 h]
    rw [psi, hglue, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)

theorem psi_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : psi t = 0 := by
  have h : 1 - t ^ 2 ≤ 0 := by linarith [(one_le_sq_iff_one_le_abs t).2 ht]
  simp [psi, expNegInvGlue.zero_of_nonpos h]

namespace Bump

theorem fn_contDiff (β : Bump) : ContDiff ℝ ∞ β.fn :=
  contDiff_const.mul (psi_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem fn_nonneg (β : Bump) (x : ℝ) : 0 ≤ β.fn x :=
  mul_nonneg β.a_nonneg (psi_nonneg _)

theorem fn_le (β : Bump) (x : ℝ) : β.fn x ≤ β.a :=
  mul_le_of_le_one_right β.a_nonneg (psi_le_one _)

theorem fn_center (β : Bump) : β.fn β.q = β.a := by
  simp [fn, psi_zero]

theorem fn_eq_zero_of_notMem (β : Bump) {x : ℝ} (hx : x ∉ β.supp) : β.fn x = 0 := by
  simp only [supp, mem_ofPred_eq, not_and, not_le] at hx
  rcases β.a_nonneg.eq_or_lt with ha | ha
  · simp [fn, ← ha]
  · have h1 : 1 ≤ |(x - β.q) / β.r| := by
      rw [abs_div, abs_of_pos β.r_pos, one_le_div β.r_pos]
      exact (hx ha).le
    simp [fn, psi_eq_zero h1]

theorem mem_supp_iff (β : Bump) (x : ℝ) :
    x ∈ β.supp ↔ 0 < β.a ∧ x ∈ Icc (β.q - β.r) (β.q + β.r) := by
  simp only [supp, mem_ofPred_eq, mem_Icc, abs_le]
  constructor
  · rintro ⟨ha, h1, h2⟩
    exact ⟨ha, by linarith, by linarith⟩
  · rintro ⟨ha, h1, h2⟩
    exact ⟨ha, by linarith, by linarith⟩

/-- The unit-amplitude bump `x ↦ ψ((x - q) / r)` is smooth and vanishes outside
`[q - r, q + r]`, so all its derivatives up to order `j` are uniformly bounded. -/
theorem exists_iteratedDeriv_bound_unit (q r : ℝ) (hr : 0 < r) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ j, ∀ x,
      |iteratedDeriv k (fun y => psi ((y - q) / r)) x| ≤ C := by
  set g : ℝ → ℝ := fun y => psi ((y - q) / r) with hg
  have hsmooth : ContDiff ℝ ∞ g :=
    psi_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (K := Icc (q - r) (q + r)) isCompact_Icc fun y hy => ?_
    have h1 : 1 ≤ |(y - q) / r| := by
      rw [abs_div, abs_of_pos hr, one_le_div hr]
      by_contra h
      exact hy ⟨by linarith [neg_abs_le (y - q)], by linarith [le_abs_self (y - q)]⟩
    exact psi_eq_zero h1
  obtain ⟨C, hC0, hC⟩ := hsupp.exists_bound_iteratedFDeriv hsmooth j
  refine ⟨C, hC0, fun k hk x => ?_⟩
  have := hC k hk x
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this

/-- For fixed centre, radius and order `j`, all derivatives up to order `j` of the bump
are bounded by a constant multiple of the amplitude. -/
theorem exists_iteratedDeriv_bound (q r : ℝ) (hr : 0 < r) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (ha : 0 ≤ a), ∀ k ≤ j, ∀ x,
      |iteratedDeriv k (Bump.fn ⟨a, q, r, ha, hr⟩) x| ≤ a * M := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedDeriv_bound_unit q r hr j
  refine ⟨C, hC0, fun a ha k hk x => ?_⟩
  have h : iteratedDeriv k (Bump.fn ⟨a, q, r, ha, hr⟩) x
      = a * iteratedDeriv k (fun y => psi ((y - q) / r)) x :=
    iteratedDeriv_const_mul_field a (fun y => psi ((y - q) / r))
  rw [h, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hC k hk x) ha

end Bump

end SmoothDimensionDrop
