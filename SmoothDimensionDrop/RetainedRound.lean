module

public import SmoothDimensionDrop.WordSeparation

@[expose] public section

namespace SmoothDimensionDrop.RetainedRound

open Metric DimensionStability

/-- The geometric conclusions retained after a single finite perturbation. -/
structure Certificate {A : Type*} (g : A → ℝ → ℝ) (t v ε : ℝ) (u w : List A) where
  radius : ℝ
  positive : 0 < radius
  count : ℕ
  cover : Fin count → Set ℝ
  cost : ∑ i, ediam (cover i)^t ≤ ENNReal.ofReal ε
  persists : ∀ h K, (∀ i, RegularBranch 1 (h i)) → IsAttractor h K → Within h g radius →
    K ⊆ ⋃ i, cover i ∧ ENNReal.ofReal v ≤ dimH K ∧
      (u ≠ w → ∃ x ∈ K, wordMap h u x ≠ wordMap h w x)

/-- Openness of all three conditions supplies one tolerance, chosen after the
maps are fixed. Equality of the two listed words imposes no condition. -/
theorem certify {A : Type*} [Fintype A] [Nonempty A] {t ε v : ℝ}
    {g : A → ℝ → ℝ} (hg : ∀ i, RegularBranch 1 (g i)) {K : Set ℝ} (hK : IsAttractor g K)
    (hv : 0 < v) (hd : ENNReal.ofReal v < dimH K) (u w : List A)
    (hsep : u ≠ w → ∃ x ∈ K, wordMap g u x ≠ wordMap g w x)
    {m : ℕ} (U : Fin m → Set ℝ) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i)
    (hcost : ∑ i, ediam (U i)^t ≤ ENNReal.ofReal ε) :
    Nonempty (Certificate g t v ε u w) := by
  obtain ⟨d,hd',hdim⟩ := lower_bound_persists hg hK (Real.toNNReal_pos.mpr hv) hd
  obtain ⟨c,hc',hcover⟩ := DimensionStability.open_cover_persists hg hK (isOpen_iUnion ho) hc
  obtain ⟨e,he,hsep'⟩ := WordSeparation.attractor_inequality_persists hg hK hsep
  exact ⟨⟨min c (min d e),lt_min hc' (lt_min hd' he),m,U,hcost,fun h K' hh hK' hnear =>
    ⟨hcover h hh (within_mono hnear (min_le_left ..)) K' hK',
      hdim h hh (within_mono hnear ((min_le_right ..).trans (min_le_left ..))) K' hK',
      hsep' h K' hh hK' (within_mono hnear ((min_le_right ..).trans (min_le_right ..)))⟩⟩⟩

end SmoothDimensionDrop.RetainedRound
