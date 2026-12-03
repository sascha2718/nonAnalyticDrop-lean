module

public import SmoothDimensionDrop.PositiveMeasureDefs

@[expose] public section

/-! Real-variable lemmas for the chain argument: membership in an unordered interval, the
union of an interval with a shifted copy, and the final growth contradiction. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set

/-- A point `x` with `(x - a) (b - x) ≥ 0` lies between `a` and `b`. -/
theorem mem_uIcc_of_mul_nonneg {a b x : ℝ} (h : 0 ≤ (x - a) * (b - x)) : x ∈ uIcc a b := by
  rw [mem_uIcc]
  rcases le_total a b with hab | hab
  · left
    constructor
    · by_contra hx
      nlinarith [not_le.mp hx]
    · by_contra hx
      nlinarith [not_le.mp hx]
  · right
    constructor
    · by_contra hx
      nlinarith [not_le.mp hx]
    · by_contra hx
      nlinarith [not_le.mp hx]

/-- The case `a₁ ≤ a₂` of `overlap`. -/
theorem overlap_of_le {a₁ a₂ b₁ b₂ s ε : ℝ} (h12 : a₁ ≤ a₂) (hε : ε ≤ |s|)
    (hb₁ : |b₁ - a₁ - s| ≤ ε) (hb₂ : |b₂ - a₂ - s| ≤ ε) (hlen : |s| + ε ≤ |a₂ - a₁|) :
    ∃ lo hi : ℝ, uIcc a₁ a₂ ⊆ Icc lo hi ∧ uIcc b₁ b₂ ⊆ Icc lo hi ∧
      (∀ x ∈ Icc lo hi, x ∈ uIcc a₁ a₂ ∨ x ∈ uIcc b₁ b₂) ∧
      |a₂ - a₁| + |s| - ε ≤ hi - lo ∧ hi - lo ≤ |a₂ - a₁| + |s| + ε := by
  rw [abs_of_nonneg (sub_nonneg.2 h12)] at hlen ⊢
  rw [abs_le] at hb₁ hb₂
  rw [uIcc_of_le h12]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at hε hlen ⊢
    have h1 : b₁ ≤ b₂ := by linarith
    refine ⟨a₁, b₂, Icc_subset_Icc le_rfl (by linarith), ?_, ?_, by linarith, by linarith⟩
    · rw [uIcc_of_le h1]
      exact Icc_subset_Icc (by linarith) le_rfl
    · intro x hx
      by_cases hxa : x ≤ a₂
      · exact Or.inl ⟨hx.1, hxa⟩
      · right
        rw [uIcc_of_le h1]
        exact ⟨by linarith, hx.2⟩
  · rw [abs_of_nonpos hs] at hε hlen ⊢
    have h1 : b₁ ≤ b₂ := by linarith
    refine ⟨b₁, a₂, Icc_subset_Icc (by linarith) le_rfl, ?_, ?_, by linarith, by linarith⟩
    · rw [uIcc_of_le h1]
      exact Icc_subset_Icc le_rfl (by linarith)
    · intro x hx
      by_cases hxa : a₁ ≤ x
      · exact Or.inl ⟨hxa, hx.2⟩
      · right
        rw [uIcc_of_le h1]
        exact ⟨hx.1, by linarith⟩

/-- An interval `[a₁, a₂]` (in either order) and a copy whose endpoints are shifted by
almost the same amount `s` overlap. Their union is an interval whose length is the original
length plus `|s|`, up to the error `ε`. -/
theorem overlap {a₁ a₂ b₁ b₂ s ε : ℝ} (hε : ε ≤ |s|)
    (hb₁ : |b₁ - a₁ - s| ≤ ε) (hb₂ : |b₂ - a₂ - s| ≤ ε) (hlen : |s| + ε ≤ |a₂ - a₁|) :
    ∃ lo hi : ℝ, uIcc a₁ a₂ ⊆ Icc lo hi ∧ uIcc b₁ b₂ ⊆ Icc lo hi ∧
      (∀ x ∈ Icc lo hi, x ∈ uIcc a₁ a₂ ∨ x ∈ uIcc b₁ b₂) ∧
      |a₂ - a₁| + |s| - ε ≤ hi - lo ∧ hi - lo ≤ |a₂ - a₁| + |s| + ε := by
  rcases le_total a₁ a₂ with h | h
  · exact overlap_of_le h hε hb₁ hb₂ hlen
  · rw [abs_sub_comm] at hlen
    obtain ⟨lo, hi, h1, h2, h3, h4, h5⟩ := overlap_of_le h hε hb₂ hb₁ hlen
    refine ⟨lo, hi, uIcc_comm a₁ a₂ ▸ h1, uIcc_comm b₁ b₂ ▸ h2, fun x hx => ?_, ?_, ?_⟩
    · rw [uIcc_comm a₁, uIcc_comm b₁]
      exact h3 x hx
    · rw [abs_sub_comm]; exact h4
    · rw [abs_sub_comm]; exact h5

/-- The final contradiction. If `1 ≤ ρ < q^(1-t)`, then it is impossible that for every `k`
there are `ℓ, g, L > 0` with `ℓ ≥ q^k g`, `g ≤ γ ρ^k L` and `ℓ L^t ≤ C₃ g ℓ^t`. -/
theorem growth_contradiction {t q ρ γ C₃ : ℝ} (ht : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q)
    (hρ : 1 ≤ ρ) (hqρ : ρ < q ^ (1 - t)) (hγ : 0 < γ)
    (h : ∀ k : ℕ, ∃ ℓ g L : ℝ, 0 < g ∧ 0 < L ∧ q ^ k * g ≤ ℓ ∧ g ≤ γ * ρ ^ k * L ∧
      ℓ * L ^ t ≤ C₃ * g * ℓ ^ t) : False := by
  set q₁ := q ^ (1 - t) with hq₁
  have hρ0 : 0 < ρ := by linarith
  have hθ : 1 < q₁ / ρ := (one_lt_div hρ0).2 hqρ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C₃ * γ ^ t) hθ
  obtain ⟨ℓ, g, L, hg, hL, hℓg, hgL, hpack⟩ := h k
  have hqk : 0 < q ^ k := pow_pos (by linarith) k
  have hℓ : 0 < ℓ := lt_of_lt_of_le (mul_pos hqk hg) hℓg
  have h1 : ℓ ^ (1 - t) * L ^ t ≤ C₃ * g := by
    have hℓt : 0 < ℓ ^ t := Real.rpow_pos_of_pos hℓ t
    have h' : ℓ ^ (1 - t) * L ^ t * ℓ ^ t ≤ C₃ * g * ℓ ^ t := by
      calc ℓ ^ (1 - t) * L ^ t * ℓ ^ t = (ℓ ^ (1 - t) * ℓ ^ t) * L ^ t := by ring
        _ = ℓ * L ^ t := by rw [← Real.rpow_add hℓ, sub_add_cancel, Real.rpow_one]
        _ ≤ C₃ * g * ℓ ^ t := hpack
    exact le_of_mul_le_mul_right h' hℓt
  have h2 : q₁ ^ k * g ^ (1 - t) ≤ ℓ ^ (1 - t) := by
    have h' : (q ^ k * g) ^ (1 - t) ≤ ℓ ^ (1 - t) :=
      Real.rpow_le_rpow (by positivity) hℓg (by linarith)
    rwa [Real.mul_rpow hqk.le hg.le, ← Real.rpow_pow_comm (by linarith : (0 : ℝ) ≤ q)] at h'
  have h3 : g ^ t ≤ γ ^ t * ρ ^ k * L ^ t := by
    have h' : g ^ t ≤ (γ * ρ ^ k * L) ^ t := Real.rpow_le_rpow hg.le hgL ht.le
    rw [Real.mul_rpow (by positivity) hL.le, Real.mul_rpow hγ.le (by positivity)] at h'
    have hρk : (ρ ^ k) ^ t ≤ ρ ^ k := Real.rpow_le_self_of_one_le (one_le_pow₀ hρ) ht1.le
    calc g ^ t ≤ γ ^ t * (ρ ^ k) ^ t * L ^ t := h'
      _ ≤ γ ^ t * ρ ^ k * L ^ t := by gcongr
  have hgg : g ^ (1 - t) * g ^ t = g := by
    rw [← Real.rpow_add hg, sub_add_cancel, Real.rpow_one]
  have h4 : q₁ ^ k * g ≤ (γ ^ t * ρ ^ k * C₃) * g := by
    calc q₁ ^ k * g = q₁ ^ k * g ^ (1 - t) * g ^ t := by rw [mul_assoc, hgg]
      _ ≤ ℓ ^ (1 - t) * (γ ^ t * ρ ^ k * L ^ t) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = γ ^ t * ρ ^ k * (ℓ ^ (1 - t) * L ^ t) := by ring
      _ ≤ γ ^ t * ρ ^ k * (C₃ * g) := by gcongr
      _ = (γ ^ t * ρ ^ k * C₃) * g := by ring
  have h5 : q₁ ^ k ≤ γ ^ t * ρ ^ k * C₃ := le_of_mul_le_mul_right h4 hg
  have h6 : (q₁ / ρ) ^ k ≤ C₃ * γ ^ t := by
    rw [div_pow, div_le_iff₀ (pow_pos hρ0 k)]
    linarith
  linarith

end SmoothDimensionDrop.NearIdentityChains
