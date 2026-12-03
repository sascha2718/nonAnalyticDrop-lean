module

public import SmoothDimensionDrop.NearIdentityChainsStep
public import SmoothDimensionDrop.NearIdentityChainsPacking

@[expose] public section

/-! The first chain, the induction step driven by a close pair that differs on the attractor,
and the packing inequality in the normalised form used for the final contradiction. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry PositiveMeasure

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

theorem IsChain.lamLo_le_lamHi {z₀ lo hi g lamLo lamHi : ℝ}
    (hch : IsChain f z₀ lo hi g lamLo lamHi) (hlo : lo ≤ hi) : lamLo ≤ lamHi := by
  obtain ⟨W, -, -, h1, h2⟩ := hch.2 lo ⟨le_rfl, hlo⟩
  linarith

/-- The first chain: an interval of length `ℓ₀` in `I` containing `z₀`, with the single point
`z₀ = f_[] z₀`. -/
theorem initial_chain {z₀ : ℝ} (hz₀ : z₀ ∈ I) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ₀1 : ℓ₀ ≤ 1) :
    ∃ lo : ℝ, IsChain f z₀ lo (lo + ℓ₀) ℓ₀ 1 1 := by
  set lo := min z₀ (1 - ℓ₀) with hlodef
  have hlo0 : 0 ≤ lo := le_min hz₀.1 (by linarith)
  have hlo1 : lo ≤ 1 - ℓ₀ := min_le_right _ _
  have hz₀lo : lo ≤ z₀ := min_le_left _ _
  have hz₀hi : z₀ ≤ lo + ℓ₀ := by
    have : z₀ - ℓ₀ ≤ lo := le_min (by linarith) (by linarith [hz₀.2])
    linarith
  refine ⟨lo, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx => ⟨[], ?_⟩⟩
  rw [deriv_nil hz₀]
  refine ⟨⟨hz₀lo, hz₀hi⟩, ?_, by simp, by simp⟩
  change |x - z₀| ≤ ℓ₀
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- The induction step driven by a close pair whose maps differ at a point `y` of the
attractor. The word `c` is chosen by `exists_cylinder_scale`. -/
theorem chain_step_of_pair [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {z₀ : ℝ} (hz₀ : z₀ ∈ K) {a b D κ c₀ ℓmax : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b < 1) (hfLip : ∀ i, intervalLip (f i) ≤ b)
    (hlow : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|) (hD : 1 ≤ D)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    (hlip1 : ∀ V : List ι, intervalLip (wordMap f V) ≤ 1)
    (hc₀a : 4 * D ^ 3 * c₀ ≤ a) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκc : 4 * κ ≤ c₀)
    (hshort : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ ℓmax →
      |derivWithin (wordMap f V) I x| ≤ (1 + κ / 4) * |derivWithin (wordMap f V) I y|)
    {lo hi g lamLo lamHi : ℝ} (hch : IsChain f z₀ lo hi g lamLo lamHi) (hℓ : 0 < hi - lo)
    (hℓmax : hi - lo ≤ ℓmax) (hlamLo : 0 ≤ lamLo)
    {η : ℝ} (hη1 : η * D ≤ κ / 2) (hη2 : 4 * D ^ 3 * η ≤ κ * a * (hi - lo))
    (hη3 : 5 * D ^ 3 * η ≤ a * ℓmax)
    {u w : List ι} (hclose : Close f η u w) {y : ℝ} (hy : y ∈ K)
    (hne : wordMap f u y ≠ wordMap f w y) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ lo' hi' : ℝ,
      IsChain f z₀ lo' hi' ((1 + κ) * μ * g) ((1 - κ) * μ * lamLo) ((1 + κ) * μ * lamHi) ∧
      (1 + c₀ / 2) * ((1 + κ) * μ * (hi - lo)) ≤ hi' - lo' ∧ hi' - lo' ≤ ℓmax := by
  set ℓ := hi - lo with hℓdef
  set r := intervalLip (wordMap f u) with hrdef
  set s := wordMap f w y - wordMap f u y with hsdef
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hr : 0 < r := lip_pos hf u
  have hη0 : 0 ≤ η := close_nonneg hf hclose
  have hs : 0 < |s| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hsη : |s| ≤ η * r := by
    rw [hsdef, abs_sub_comm]
    exact (hclose y (hK.subset_I hy)).1
  have har : 0 < a * ℓ * r := by positivity
  set ϱ := 2 * D ^ 3 * |s| / (a * ℓ * r) with hϱdef
  have hϱeq : ϱ * (a * ℓ * r) = 2 * D ^ 3 * |s| := div_mul_cancel₀ _ har.ne'
  have hϱ : 0 < ϱ := by positivity
  have hϱ1 : ϱ ≤ 1 := by
    rw [hϱdef, div_le_one har]
    have h1 : 2 * D ^ 3 * |s| ≤ 2 * D ^ 3 * (η * r) :=
      mul_le_mul_of_nonneg_left hsη (by positivity)
    have h2 : (4 * D ^ 3 * η) * r ≤ (κ * a * ℓ) * r := mul_le_mul_of_nonneg_right hη2 hr.le
    have h3 : κ * (a * ℓ * r) ≤ 1 / 4 * (a * ℓ * r) := mul_le_mul_of_nonneg_right hκ1 har.le
    nlinarith
  obtain ⟨c, ⟨y', hy', hcy⟩, hclow, hcup⟩ :=
    exists_cylinder_scale hf hK ha hD hb hb1 hfLip hlow hdist hy hϱ hϱ1
  have hc1 : a * ℓ * r * intervalLip (wordMap f c) ≤ 2 * D ^ 3 * |s| := by
    rw [← hϱeq]
    calc a * ℓ * r * intervalLip (wordMap f c) = (a * ℓ * r) * intervalLip (wordMap f c) := rfl
      _ ≤ (a * ℓ * r) * ϱ := mul_le_mul_of_nonneg_left hcup har.le
      _ = _ := by ring
  have hc2 : 2 * D ^ 2 * |s| < ℓ * r * intervalLip (wordMap f c) := by
    have h : ϱ * a / D * (ℓ * r) < intervalLip (wordMap f c) * (ℓ * r) :=
      mul_lt_mul_of_pos_right hclow (by positivity)
    have h' : ϱ * a / D * (ℓ * r) = 2 * D ^ 2 * |s| := by
      calc ϱ * a / D * (ℓ * r) = ϱ * (a * ℓ * r) / D := by ring
        _ = 2 * D ^ 3 * |s| / D := by rw [hϱeq]
        _ = 2 * D ^ 2 * |s| := by rw [div_eq_iff hD0.ne']; ring
    linarith
  subst hcy
  exact chain_step hf hK hz₀ ha ha1 hD hdist hlip1 hc₀a hκ hκ1 hκc hshort hch hℓ hℓmax
    hlamLo hη1 hη2 hη3 hclose hy' hc1 hc2

/-- The packing inequality for a chain with `g = γ lamHi` and `g ≤ ℓ`, in the form
`ℓ lamLo^t ≤ 3 C M^2 g ℓ^t` with `M = 1 + 2 D / γ`. -/
theorem packing_normalised {t C D γ ℓ lamLo lamHi : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 < C) (hD : 0 < D) (hγ : 0 < γ) (hℓ : 0 < ℓ) (hlamHi : 0 < lamHi) (hgℓ : γ * lamHi ≤ ℓ)
    (hpk : ℓ / (3 * (γ * lamHi + 2 * D * lamHi)) * lamLo ^ t ≤ C * (ℓ + D * lamHi) ^ t) :
    ℓ * lamLo ^ t ≤ 3 * C * (1 + 2 * D / γ) ^ 2 * (γ * lamHi) * ℓ ^ t := by
  set M := 1 + 2 * D / γ with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * D / γ := by positivity
    linarith
  have hG : γ * lamHi + 2 * D * lamHi = M * (γ * lamHi) := by
    rw [hMdef]; field_simp
  have hR : ℓ + D * lamHi ≤ M * ℓ := by
    have h1 : D * lamHi = D / γ * (γ * lamHi) := by field_simp
    have h2 : D / γ * (γ * lamHi) ≤ D / γ * ℓ := mul_le_mul_of_nonneg_left hgℓ (by positivity)
    have h3 : 0 ≤ D / γ * ℓ := by positivity
    rw [hMdef]
    have h4 : 2 * D / γ * ℓ = 2 * (D / γ * ℓ) := by ring
    nlinarith
  have hRt : (ℓ + D * lamHi) ^ t ≤ M * ℓ ^ t := by
    calc (ℓ + D * lamHi) ^ t ≤ (M * ℓ) ^ t := Real.rpow_le_rpow (by positivity) hR ht.le
      _ = M ^ t * ℓ ^ t := Real.mul_rpow (by positivity) hℓ.le
      _ ≤ M * ℓ ^ t := by
          gcongr
          exact Real.rpow_le_self_of_one_le hM1 ht1
  have hpos : 0 < 3 * (M * (γ * lamHi)) := by positivity
  rw [hG, div_mul_eq_mul_div, div_le_iff₀ hpos] at hpk
  calc ℓ * lamLo ^ t ≤ C * (ℓ + D * lamHi) ^ t * (3 * (M * (γ * lamHi))) := hpk
    _ ≤ C * (M * ℓ ^ t) * (3 * (M * (γ * lamHi))) := by gcongr
    _ = 3 * C * M ^ 2 * (γ * lamHi) * ℓ ^ t := by ring

end SmoothDimensionDrop.NearIdentityChains
