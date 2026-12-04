module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Chains: intervals in which the points `f_W 0` of words with controlled derivative at
`0` are dense. The image of a chain under a word map with controlled derivative is again
dense in the image interval. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- `[lo, hi] ⊆ I` is a chain with derivative window `[lamLo, lamHi]` and gap `γ lamHi`: every
point of `[lo, hi]` is within `γ lamHi` of a point `f_W 0 ∈ [lo, hi]` with
`lamLo ≤ |f_W'(0)| ≤ lamHi`. -/
def IsChain (f : ι → ℝ → ℝ) (lo hi γ lamLo lamHi : ℝ) : Prop :=
  Icc lo hi ⊆ I ∧ ∀ x ∈ Icc lo hi, ∃ W : List ι, wordMap f W 0 ∈ Icc lo hi ∧
    |x - wordMap f W 0| ≤ γ * lamHi ∧ lamLo ≤ |derivWithin (wordMap f W) I 0| ∧
    |derivWithin (wordMap f W) I 0| ≤ lamHi

/-- The image of a chain under a word map `f_U` with `mLo ≤ |f_U'| ≤ mHi` on the chain
interval is dense in the interval between `f_U lo` and `f_U hi`, with derivative window
`[mLo lamLo, mHi lamHi]` and gap `γ mHi lamHi`. -/
theorem image_dense (hf : ∀ i, RegularBranch α (f i))
    {lo hi γ lamLo lamHi : ℝ} (hch : IsChain f lo hi γ lamLo lamHi) (hlo : lo ≤ hi)
    (hlamLo : 0 ≤ lamLo) (U : List ι) {mLo mHi : ℝ}
    (hm : ∀ ξ ∈ Icc lo hi, mLo ≤ |derivWithin (wordMap f U) I ξ| ∧
      |derivWithin (wordMap f U) I ξ| ≤ mHi) :
    ∀ x' ∈ uIcc (wordMap f U lo) (wordMap f U hi), ∃ W : List ι,
      wordMap f W 0 ∈ uIcc (wordMap f U lo) (wordMap f U hi) ∧
      |x' - wordMap f W 0| ≤ γ * (mHi * lamHi) ∧
      mLo * lamLo ≤ |derivWithin (wordMap f W) I 0| ∧
      |derivWithin (wordMap f W) I 0| ≤ mHi * lamHi := by
  intro x' hx'
  have hJ := hch.1
  have hU := word_contDiffOn hf U
  have hc : ContinuousOn (wordMap f U) (Icc lo hi) := hU.continuousOn.mono hJ
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (uIcc_of_le hlo ▸ hc) hx'
  rw [uIcc_of_le hlo] at hx
  obtain ⟨W, hp, hxp, hlo', hhi'⟩ := hch.2 x hx
  have hmHi : 0 ≤ mHi := (abs_nonneg _).trans (hm lo ⟨le_rfl, hlo⟩).2
  -- `f_U` is injective, hence monotone, on `[lo, hi]`.
  have hmono := hc.strictMonoOn_of_injOn_Icc' hlo
    ((word_injOn hf U).mono hJ)
  refine ⟨U ++ W, ?_, ?_, ?_, ?_⟩
  · rw [wordMap_append]
    rcases hmono with h | h
    exacts [Icc_subset_uIcc (h.monotoneOn.mapsTo_Icc hp),
      Icc_subset_uIcc' (h.antitoneOn.mapsTo_Icc hp)]
  · rw [wordMap_append, Function.comp_apply]
    exact ((convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ => ((hU.differentiableOn one_ne_zero ξ (hJ hξ)).hasDerivWithinAt).mono hJ)
      (fun ξ hξ => (hm ξ hξ).2) hp hx).trans
      ((mul_le_mul_of_nonneg_left hxp hmHi).trans_eq (by ring))
  · rw [word_derivative_append hf U W unitInterval.zero_mem, abs_mul]
    exact mul_le_mul (hm _ hp).1 hlo' hlamLo (abs_nonneg _)
  · rw [word_derivative_append hf U W unitInterval.zero_mem, abs_mul]
    exact mul_le_mul (hm _ hp).2 hhi' (abs_nonneg _) hmHi

end SmoothDimensionDrop.NearIdentityChains
