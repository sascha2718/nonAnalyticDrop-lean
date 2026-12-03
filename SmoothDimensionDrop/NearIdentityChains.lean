module

public import SmoothDimensionDrop.PositiveMeasureDefs
public import SmoothDimensionDrop.NearIdentityChainsInduction

@[expose] public section

/-! Under the packing bound at an exponent `t < 1`, word maps that are sufficiently close
in `C¹` relative to their size agree on the attractor.

If close pairs that differ on the attractor exist at every scale, they produce chains:
intervals in which points `f_W z₀` with comparable derivatives at `z₀` are `g`-dense. Each
close pair turns a chain into the union of two almost translated copies of it, which
multiplies the ratio of spread to gap by `1 + c₀ / 2` while the derivative window widens only
by `(1 + κ) / (1 - κ)`. The packing bound fails for a long enough sequence of steps. -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set Filter Topology
open IntervalGeometry NearIdentityChains

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The identity is isolated among the relative positions of cylinders: there is `η > 0`
such that `η`-close word maps agree on the attractor. -/
theorem eqOn_of_close (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {t C : ℝ} (ht : 0 < t) (ht1 : t < 1) (hC : 0 < C) (hpack : Packing f K t C) :
    ∃ η : ℝ, 0 < η ∧ ∀ u w : List ι, Close f η u w →
      Set.EqOn (wordMap f u) (wordMap f w) K := by
  by_contra hcon
  push Not at hcon
  -- Constants of the system.
  obtain ⟨a, b, -, ha, hb, hb1, -, hfLip, hlow, -⟩ := generator_bounds hf
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hlip1 : ∀ V : List ι, intervalLip (wordMap f V) ≤ 1 := fun V =>
    (lip_le_pow hf hb hfLip V).trans (pow_le_one₀ hb hb1.le)
  have ha1 : a ≤ 1 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have h1 := hlow i 0 h0
    have h2 := ConformalPressure.derivative_le_lip (hf i).2.1 h0
    linarith [hfLip i]
  -- Constants of the argument.
  set c₀ := a / (4 * D ^ 3) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀a : 4 * D ^ 3 * c₀ ≤ a := by rw [hc₀def, mul_div_cancel₀ _ (by positivity)]
  set q := 1 + c₀ / 2 with hqdef
  have hq : 1 < q := by linarith
  set q₁ := q ^ (1 - t) with hq₁def
  have hq₁ : 1 < q₁ := Real.one_lt_rpow hq (by linarith)
  set κ := min (1 / 4) (min (c₀ / 4) ((q₁ - 1) / (2 * (q₁ + 1)))) with hκdef
  have hκ : 0 < κ :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκc : 4 * κ ≤ c₀ := by
    have : κ ≤ c₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hκq : κ * (2 * (q₁ + 1)) ≤ q₁ - 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  set ρ := (1 + κ) / (1 - κ) with hρdef
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef, le_div_iff₀ (by linarith)]
    linarith
  have hρq : ρ < q₁ := by
    rw [hρdef, div_lt_iff₀ (by linarith)]
    nlinarith
  have hρκ : ρ * (1 - κ) = 1 + κ := div_mul_cancel₀ _ (by linarith)
  obtain ⟨ℓmax, hℓmax, hℓmax1, hshort⟩ := exists_short_distortion hα hf (κ := κ / 4) (by positivity)
  obtain ⟨z₀, hz₀⟩ := hK.nonempty
  have hz₀I := hK.subset_I hz₀
  -- Chains with growing spread-to-gap ratio.
  have hP : ∀ k : ℕ, ∃ lo hi g lamLo lamHi : ℝ, IsChain f z₀ lo hi g lamLo lamHi ∧
      0 < hi - lo ∧ hi - lo ≤ ℓmax ∧ 0 < lamLo ∧ g = ℓmax * lamHi ∧ q ^ k * g ≤ hi - lo ∧
      lamHi ≤ ρ ^ k * lamLo := by
    intro k
    induction k with
    | zero =>
      obtain ⟨lo, hch⟩ := initial_chain (f := f) hz₀I hℓmax (by linarith)
      refine ⟨lo, lo + ℓmax, ℓmax, 1, 1, hch, by rw [add_sub_cancel_left]; exact hℓmax,
        by rw [add_sub_cancel_left], one_pos, (mul_one ℓmax).symm, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨lo, hi, g, lamLo, lamHi, hch, hℓ, hℓmax', hlamLo, hg, hgrow, hratio⟩ := ih
      set η := min (κ / (2 * D)) (min (κ * a * (hi - lo) / (4 * D ^ 3)) (a * ℓmax / (5 * D ^ 3)))
        with hηdef
      have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have hη1 : η * D ≤ κ / 2 := by
        have h := (le_div_iff₀ (by positivity)).mp (min_le_left _ _ : η ≤ κ / (2 * D))
        linarith
      have hη2 : 4 * D ^ 3 * η ≤ κ * a * (hi - lo) := by
        have h := (le_div_iff₀ (by positivity)).mp
          ((min_le_right _ _).trans (min_le_left _ _) : η ≤ κ * a * (hi - lo) / (4 * D ^ 3))
        linarith
      have hη3 : 5 * D ^ 3 * η ≤ a * ℓmax := by
        have h := (le_div_iff₀ (by positivity)).mp
          ((min_le_right _ _).trans (min_le_right _ _) : η ≤ a * ℓmax / (5 * D ^ 3))
        linarith
      obtain ⟨u, w, hclose, hne⟩ := hcon η hη
      obtain ⟨y, hy, hney⟩ : ∃ y ∈ K, wordMap f u y ≠ wordMap f w y := by
        by_contra h
        push Not at h
        exact hne h
      obtain ⟨μ, hμ, lo', hi', hch', hgrow', hshort'⟩ := chain_step_of_pair hf hK hz₀ ha ha1 hb
        hb1 hfLip hlow hD hdist hlip1 hc₀a hκ hκ1 hκc hshort hch hℓ hℓmax' hlamLo.le hη1 hη2 hη3
        hclose hy hney
      refine ⟨lo', hi', (1 + κ) * μ * g, (1 - κ) * μ * lamLo, (1 + κ) * μ * lamHi, hch', ?_,
        hshort', ?_, ?_, ?_, ?_⟩
      · have : 0 < (1 + c₀ / 2) * ((1 + κ) * μ * (hi - lo)) := by positivity
        linarith
      · have : 0 < 1 - κ := by linarith
        positivity
      · rw [hg]; ring
      · calc q ^ (k + 1) * ((1 + κ) * μ * g) = q * ((1 + κ) * μ * (q ^ k * g)) := by ring
          _ ≤ q * ((1 + κ) * μ * (hi - lo)) := by gcongr
          _ ≤ hi' - lo' := hgrow'
      · calc (1 + κ) * μ * lamHi ≤ (1 + κ) * μ * (ρ ^ k * lamLo) := by gcongr
          _ = ρ ^ k * (ρ * (1 - κ)) * μ * lamLo := by rw [hρκ]; ring
          _ = ρ ^ (k + 1) * ((1 - κ) * μ * lamLo) := by ring
  -- The packing bound contradicts the growth.
  refine growth_contradiction (γ := ℓmax) (C₃ := 3 * C * (1 + 2 * D / ℓmax) ^ 2) ht ht1 hq.le
    hρ1 hρq hℓmax (fun k => ?_)
  obtain ⟨lo, hi, g, lamLo, lamHi, hch, hℓ, -, hlamLo, hg, hgrow, hratio⟩ := hP k
  have hlamHi : 0 < lamHi := hlamLo.trans_le (hch.lamLo_le_lamHi (by linarith))
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgℓ : ℓmax * lamHi ≤ hi - lo := by
    have : g ≤ q ^ k * g := le_mul_of_one_le_left hg0.le (one_le_pow₀ hq.le)
    linarith [hg]
  have hpk := chain_packing hf hK hz₀ hD hdist hpack hch (by linarith) hg0 hlamLo
  rw [hg] at hpk
  refine ⟨hi - lo, g, lamLo, hg0, hlamLo, hgrow, ?_, ?_⟩
  · rw [hg]
    calc ℓmax * lamHi ≤ ℓmax * (ρ ^ k * lamLo) := by gcongr
      _ = ℓmax * ρ ^ k * lamLo := by ring
  · rw [hg]
    exact packing_normalised ht ht1.le hC hD0 hℓmax hℓ hlamHi hgℓ hpk

end SmoothDimensionDrop.PositiveMeasure
