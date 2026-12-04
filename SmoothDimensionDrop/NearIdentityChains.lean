module

public import SmoothDimensionDrop.NearIdentityChainsPacking
public import SmoothDimensionDrop.NearIdentityChainsStep
public import SmoothDimensionDrop.NearIdentityChainsWords

@[expose] public section

/-! Under the packing bound at an exponent `t < 1`, word maps that are sufficiently close
in `C¹` relative to their size agree on the attractor.

If close pairs that differ on the attractor exist at every scale, they produce chains:
intervals in which points `f_W 0` with comparable derivatives at `0` are dense. Each
close pair turns a chain into the union of two almost translated copies of it, which
multiplies the ratio of spread to gap by `1 + c₀ / 2` while the derivative window widens only
by `(1 + κ) / (1 - κ)`. The packing bound fails for a long enough sequence of steps. -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set
open IntervalGeometry NearIdentityChains

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The identity is isolated among the relative positions of cylinders: there is `η > 0`
such that `η`-close word maps agree on the attractor. -/
theorem eqOn_of_close (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {t C : ℝ} (ht : 0 < t) (ht1 : t < 1) (hpack : Packing f K t C) :
    ∃ η : ℝ, 0 < η ∧ ∀ u w : List ι, Close f η u w →
      Set.EqOn (wordMap f u) (wordMap f w) K := by
  by_contra! hcon
  -- Constants of the system.
  obtain ⟨a, -, ha, -, -, -, hlow⟩ := generator_bounds fun i => (hf i).c1Branch
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ha1 : a ≤ 1 := (hlow i 0 h0).trans
    ((derivative_le_lip (hf i).2.1 h0).trans (hf i).2.2.2.1.le)
  -- Constants of the argument.
  set c₀ := a / (4 * D ^ 3) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀a : 4 * D ^ 3 * c₀ ≤ a := by rw [hc₀def, mul_div_cancel₀ _ (by positivity)]
  set q := 1 + c₀ / 2 with hqdef
  have hq : 1 < q := by linarith
  set q₁ := q ^ (1 - t)
  have hq₁ : 1 < q₁ := Real.one_lt_rpow hq (by linarith)
  set κ := min (c₀ / 4) ((q₁ - 1) / (2 * (q₁ + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hκc : 4 * κ ≤ c₀ := by linarith [min_le_left (c₀ / 4) ((q₁ - 1) / (2 * (q₁ + 1)))]
  have hκ1 : κ ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hD : (1 : ℝ) ≤ D ^ 3) hc₀.le]
  have hκq : κ * (2 * (q₁ + 1)) ≤ q₁ - 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set ρ := (1 + κ) / (1 - κ)
  have hρ1 : 1 ≤ ρ := (one_le_div (by linarith)).2 (by linarith)
  have hρq : ρ < q₁ := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  have hρκ : ρ * (1 - κ) = 1 + κ := div_mul_cancel₀ _ (by linarith)
  obtain ⟨ℓmax, hℓmax, hℓmax1, hshort⟩ := exists_short_distortion hα hf (κ := κ / 4) (by positivity)
  -- Chains with growing spread-to-gap ratio.
  have hP : ∀ k : ℕ, ∃ lo hi lamLo lamHi : ℝ, IsChain f lo hi ℓmax lamLo lamHi ∧
      hi - lo ≤ ℓmax ∧ 0 < lamLo ∧ 0 < lamHi ∧ q ^ k * (ℓmax * lamHi) ≤ hi - lo ∧
      lamHi ≤ ρ ^ k * lamLo := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ℓmax, 1, 1, ⟨Icc_subset_Icc le_rfl hℓmax1, fun x hx =>
        ⟨[], ⟨le_rfl, hℓmax.le⟩, ?_⟩⟩, by simp, one_pos, one_pos, by simp, by simp⟩
      simp [derivWithin_id 0 I (uniqueDiffOn_Icc zero_lt_one 0 h0), abs_of_nonneg hx.1, hx.2]
    | succ k ih =>
      obtain ⟨lo, hi, lamLo, lamHi, hch, hℓmax', hlamLo, hlamHi, hgrow, hratio⟩ := ih
      have hℓ : 0 < hi - lo := (by positivity : 0 < q ^ k * (ℓmax * lamHi)).trans_le hgrow
      obtain ⟨u, w, hclose, hne⟩ := hcon _ (by positivity : 0 < κ * a * (hi - lo) / (4 * D ^ 3))
      obtain ⟨y, hy, hne⟩ := not_forall₂.mp hne
      obtain ⟨μ, hμ, lo', hi', hch', hgrow', hshort'⟩ := chain_step hf hK ha ha1 hD hlow hdist
        hc₀a hκ hκ1 hκc hshort hch hℓ hℓmax' hlamLo.le hclose hy hne
      refine ⟨lo', hi', (1 - κ) * μ * lamLo, (1 + κ) * μ * lamHi, hch', hshort',
        mul_pos (mul_pos (by linarith) hμ) hlamLo, by positivity, ?_, ?_⟩
      · calc q ^ (k + 1) * (ℓmax * ((1 + κ) * μ * lamHi))
            = q * ((1 + κ) * μ * (q ^ k * (ℓmax * lamHi))) := by ring
          _ ≤ q * ((1 + κ) * μ * (hi - lo)) := by gcongr
          _ ≤ hi' - lo' := hgrow'
      · calc (1 + κ) * μ * lamHi ≤ (1 + κ) * μ * (ρ ^ k * lamLo) := by gcongr
          _ = ρ ^ (k + 1) * ((1 - κ) * μ * lamLo) := by rw [pow_succ, ← hρκ]; ring
  -- The packing bound contradicts the growth.
  refine growth_contradiction (C₃ := 3 * C * (1 + 2 * D / ℓmax) * (1 + 2 * D / ℓmax) ^ t) ht
    ht1 hq.le hρ1 hρq hℓmax fun k => ?_
  obtain ⟨lo, hi, lamLo, lamHi, hch, -, hlamLo, hlamHi, hgrow, hratio⟩ := hP k
  exact ⟨hi - lo, lamHi, lamLo, hlamHi, hlamLo, hgrow, hratio, chain_packing hf hK
    (by positivity) hdist hpack hch hℓmax hlamLo hlamHi
    ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq.le)).trans hgrow)⟩

end SmoothDimensionDrop.PositiveMeasure
