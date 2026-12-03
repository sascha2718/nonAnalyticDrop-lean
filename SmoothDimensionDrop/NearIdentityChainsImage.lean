module

public import SmoothDimensionDrop.NearIdentityChainsWords

@[expose] public section

/-! Chains: intervals in which the points `f_W z₀` of words with controlled derivative at
`z₀` are dense. The image of a chain under a word map with controlled derivative is again
dense in the image interval. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- `[lo, hi] ⊆ I` is a chain with gap `g` and derivative window `[lamLo, lamHi]`: every point
of `[lo, hi]` is within `g` of a point `f_W z₀ ∈ [lo, hi]` with
`lamLo ≤ |f_W'(z₀)| ≤ lamHi`. -/
def IsChain (f : ι → ℝ → ℝ) (z₀ lo hi g lamLo lamHi : ℝ) : Prop :=
  Icc lo hi ⊆ I ∧ ∀ x ∈ Icc lo hi, ∃ W : List ι, wordMap f W z₀ ∈ Icc lo hi ∧
    |x - wordMap f W z₀| ≤ g ∧ lamLo ≤ |derivWithin (wordMap f W) I z₀| ∧
    |derivWithin (wordMap f W) I z₀| ≤ lamHi

/-- The image of a chain under a word map `f_U` with `mLo ≤ |f_U'| ≤ mHi` on the chain
interval is `mHi g`-dense in the interval between `f_U lo` and `f_U hi`, with derivative window
`[mLo lamLo, mHi lamHi]`. -/
theorem image_dense (hf : ∀ i, RegularBranch α (f i)) {z₀ : ℝ} (hz₀ : z₀ ∈ I)
    {lo hi g lamLo lamHi : ℝ} (hch : IsChain f z₀ lo hi g lamLo lamHi) (hlo : lo ≤ hi)
    (hlamLo : 0 ≤ lamLo) (U : List ι) {mLo mHi : ℝ}
    (hm : ∀ ξ ∈ Icc lo hi, mLo ≤ |derivWithin (wordMap f U) I ξ| ∧
      |derivWithin (wordMap f U) I ξ| ≤ mHi) :
    ∀ x' ∈ uIcc (wordMap f U lo) (wordMap f U hi), ∃ W : List ι,
      wordMap f W z₀ ∈ uIcc (wordMap f U lo) (wordMap f U hi) ∧
      |x' - wordMap f W z₀| ≤ mHi * g ∧ mLo * lamLo ≤ |derivWithin (wordMap f W) I z₀| ∧
      |derivWithin (wordMap f W) I z₀| ≤ mHi * lamHi := by
  intro x' hx'
  have hJ := hch.1
  have hloI : lo ∈ I := hJ ⟨le_rfl, hlo⟩
  have hhiI : hi ∈ I := hJ ⟨hlo, le_rfl⟩
  have hcont : ContinuousOn (wordMap f U) (uIcc lo hi) :=
    (word_contDiffOn hf U).continuousOn.mono (uIcc_subset_Icc hloI hhiI)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc hcont hx'
  rw [uIcc_of_le hlo] at hx
  obtain ⟨W, hp, hxp, hlo', hhi'⟩ := hch.2 x hx
  have hpI := hJ hp
  have hxI := hJ hx
  have hmHi : 0 ≤ mHi := (abs_nonneg _).trans (hm lo ⟨le_rfl, hlo⟩).2
  refine ⟨U ++ W, ?_, ?_, ?_, ?_⟩
  · rw [wordMap_append_apply]
    exact mem_uIcc_image hf U hloI hhiI (by rw [uIcc_of_le hlo]; exact hp)
  · rw [wordMap_append_apply, abs_sub_comm]
    have h := abs_sub_le_of_deriv (word_contDiffOn hf U) hxI hpI (M := mHi)
      (fun z hz => (hm z (uIcc_subset_Icc hx hp hz)).2)
    calc _ ≤ mHi * |wordMap f W z₀ - x| := h
      _ ≤ mHi * g := mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hxp) hmHi
  · rw [deriv_append hf U W hz₀, abs_mul]
    exact mul_le_mul (hm _ hp).1 hlo' hlamLo (abs_nonneg _)
  · rw [deriv_append hf U W hz₀, abs_mul]
    exact mul_le_mul (hm _ hp).2 hhi' (abs_nonneg _) hmHi

/-- The length of the image interval of a chain interval. -/
theorem image_length (hf : ∀ i, RegularBranch α (f i)) {lo hi : ℝ} (hJ : Icc lo hi ⊆ I)
    (hlo : lo ≤ hi) (U : List ι) {mLo mHi : ℝ}
    (hm : ∀ ξ ∈ Icc lo hi, mLo ≤ |derivWithin (wordMap f U) I ξ| ∧
      |derivWithin (wordMap f U) I ξ| ≤ mHi) :
    mLo * (hi - lo) ≤ |wordMap f U hi - wordMap f U lo| ∧
      |wordMap f U hi - wordMap f U lo| ≤ mHi * (hi - lo) := by
  obtain ⟨z, hz, he⟩ := mvt (word_contDiffOn hf U) (hJ ⟨le_rfl, hlo⟩) (hJ ⟨hlo, le_rfl⟩)
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.2 hlo)]
  rw [uIcc_of_le hlo] at hz
  exact ⟨mul_le_mul_of_nonneg_right (hm z hz).1 (sub_nonneg.2 hlo),
    mul_le_mul_of_nonneg_right (hm z hz).2 (sub_nonneg.2 hlo)⟩

end SmoothDimensionDrop.NearIdentityChains
