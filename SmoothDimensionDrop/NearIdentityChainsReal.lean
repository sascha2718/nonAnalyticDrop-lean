module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Real-variable lemmas for the chain argument: the union of an interval with a shifted copy,
and the final growth contradiction. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set

/-- An interval `[a₁, a₂]` (in either order) and a copy whose endpoints are shifted by
almost the same amount `s` overlap. Their union is an interval whose length is the original
length plus `|s|`, up to the error `ε`. -/
theorem overlap {a₁ a₂ b₁ b₂ s ε : ℝ} (hε : ε ≤ |s|)
    (hb₁ : |b₁ - a₁ - s| ≤ ε) (hb₂ : |b₂ - a₂ - s| ≤ ε) (hlen : |s| + ε ≤ |a₂ - a₁|) :
    ∃ lo hi : ℝ, uIcc a₁ a₂ ⊆ Icc lo hi ∧ uIcc b₁ b₂ ⊆ Icc lo hi ∧
      (∀ x ∈ Icc lo hi, x ∈ uIcc a₁ a₂ ∨ x ∈ uIcc b₁ b₂) ∧
      |a₂ - a₁| + |s| - ε ≤ hi - lo ∧ hi - lo ≤ |a₂ - a₁| + |s| + ε := by
  wlog h12 : a₁ ≤ a₂ generalizing a₁ a₂ b₁ b₂
  · have := this hb₂ hb₁ (by rwa [abs_sub_comm]) (le_of_not_ge h12)
    rwa [uIcc_comm a₂, uIcc_comm b₂, abs_sub_comm a₁] at this
  rw [abs_of_nonneg (sub_nonneg.2 h12)] at hlen ⊢
  rw [abs_le] at hb₁ hb₂
  rw [uIcc_of_le h12, uIcc_of_le (by linarith : b₁ ≤ b₂)]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at hε hlen ⊢
    refine ⟨a₁, b₂, Icc_subset_Icc le_rfl (by linarith), Icc_subset_Icc (by linarith) le_rfl,
      fun x hx => ?_, by linarith, by linarith⟩
    rcases le_total x a₂ with h | h
    exacts [Or.inl ⟨hx.1, h⟩, Or.inr ⟨by linarith, hx.2⟩]
  · rw [abs_of_nonpos hs] at hε hlen ⊢
    refine ⟨b₁, a₂, Icc_subset_Icc (by linarith) le_rfl, Icc_subset_Icc le_rfl (by linarith),
      fun x hx => ?_, by linarith, by linarith⟩
    rcases le_total a₁ x with h | h
    exacts [Or.inl ⟨h, hx.2⟩, Or.inr ⟨hx.1, by linarith⟩]

/-- The final contradiction. If `1 ≤ ρ < q^(1-t)`, then it is impossible that for every `k`
there are `ℓ, H, L > 0` with `ℓ ≥ q^k γ H`, `H ≤ ρ^k L` and `ℓ L^t ≤ C₃ γ H ℓ^t`. -/
theorem growth_contradiction {t q ρ γ C₃ : ℝ} (ht : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q)
    (hρ : 1 ≤ ρ) (hqρ : ρ < q ^ (1 - t)) (hγ : 0 < γ)
    (h : ∀ k : ℕ, ∃ ℓ H L : ℝ, 0 < H ∧ 0 < L ∧ q ^ k * (γ * H) ≤ ℓ ∧ H ≤ ρ ^ k * L ∧
      ℓ * L ^ t ≤ C₃ * (γ * H) * ℓ ^ t) : False := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C₃ * γ ^ t) ((one_lt_div (by linarith)).2 hqρ)
  obtain ⟨ℓ, H, L, hH, hL, hℓg, hHL, hpack⟩ := h k
  set g := γ * H
  have hg : 0 < g := by positivity
  have hℓ : 0 < ℓ := (by positivity : 0 < q ^ k * g).trans_le hℓg
  have h1 : ℓ ^ (1 - t) * L ^ t ≤ C₃ * g := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hℓ t)
    rwa [mul_right_comm, ← Real.rpow_add hℓ, sub_add_cancel, Real.rpow_one]
  have h2 : (q ^ (1 - t)) ^ k * g ^ (1 - t) ≤ ℓ ^ (1 - t) := by
    rw [Real.rpow_pow_comm (by linarith), ← Real.mul_rpow (by positivity) hg.le]
    exact Real.rpow_le_rpow (by positivity) hℓg (by linarith)
  have h3 : g ^ t ≤ γ ^ t * ρ ^ k * L ^ t := by
    calc g ^ t ≤ (γ * (ρ ^ k * L)) ^ t :=
          Real.rpow_le_rpow hg.le (mul_le_mul_of_nonneg_left hHL hγ.le) ht.le
      _ = γ ^ t * (ρ ^ k) ^ t * L ^ t := by
        rw [Real.mul_rpow hγ.le (by positivity), Real.mul_rpow (by positivity) hL.le, mul_assoc]
      _ ≤ γ ^ t * ρ ^ k * L ^ t := by
        gcongr; exact Real.rpow_le_self_of_one_le (one_le_pow₀ hρ) ht1.le
  have h4 : (q ^ (1 - t)) ^ k * g ≤ γ ^ t * ρ ^ k * C₃ * g := by
    calc (q ^ (1 - t)) ^ k * g = (q ^ (1 - t)) ^ k * g ^ (1 - t) * g ^ t := by
          rw [mul_assoc, ← Real.rpow_add hg, sub_add_cancel, Real.rpow_one]
      _ ≤ ℓ ^ (1 - t) * (γ ^ t * ρ ^ k * L ^ t) := by gcongr
      _ = γ ^ t * ρ ^ k * (ℓ ^ (1 - t) * L ^ t) := by ring
      _ ≤ γ ^ t * ρ ^ k * C₃ * g := by rw [mul_assoc _ C₃]; gcongr
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  linarith [le_of_mul_le_mul_right h4 hg]

end SmoothDimensionDrop.NearIdentityChains
