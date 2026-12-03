module

public import SmoothDimensionDrop.WordSeparation
public import SmoothDimensionDrop.ExtensionGeometry

@[expose] public section

namespace SmoothDimensionDrop.RetainedRound

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

/-- The geometric conclusions retained after a single finite perturbation. -/
structure Certificate {A : Type*} (g : A → ℝ → ℝ) (α t v ε : ℝ) (u w : List A) where
  radius : ℝ
  positive : 0 < radius
  count : ℕ
  cover : Fin count → Set ℝ
  diam : ∀ i, ediam (cover i) ≤ ENNReal.ofReal ε
  cost : ∑ i, ediam (cover i)^t ≤ ENNReal.ofReal ε
  persists : ∀ h K, (∀ i, RegularBranch α (h i)) → IsAttractor h K → Stages.Within h g radius →
    K ⊆ ⋃ i, cover i ∧ ENNReal.ofReal v ≤ dimH K ∧
      (u ≠ w → ∃ x ∈ K, wordMap h u x ≠ wordMap h w x)

/-- Relabel definitionally identical physical systems, preserving the chosen radius. -/
theorem radius_cast {A : Type*} {g h : A → ℝ → ℝ} {α t v ε : ℝ} {u w : List A}
    (eq : g = h) (c : Certificate g α t v ε u w) :
    (eq ▸ c : Certificate h α t v ε u w).radius = c.radius := by cases eq; rfl

private theorem smaller {A : Type*} {g h : A → ℝ → ℝ} {r s : ℝ} (H : Stages.Within h g r)
    (hrs : r ≤ s) : Stages.Within h g s := fun i x hx => ⟨(H i x hx).1.trans hrs,(H i x hx).2.trans hrs⟩

/-- Openness of all three conditions supplies one tolerance, chosen after the
maps are fixed. Equality of the two listed words imposes no condition. -/
theorem certify {A : Type*} [Fintype A] [Nonempty A] {α t ε v : ℝ} (hα : 0 < α)
    {g : A → ℝ → ℝ} (hg : ∀ i, RegularBranch α (g i)) {K : Set ℝ} (hK : IsAttractor g K)
    (hv : 0 < v) (hd : ENNReal.ofReal v < dimH K) (u w : List A)
    (hsep : u ≠ w → ∃ x ∈ K, wordMap g u x ≠ wordMap g w x)
    {m : ℕ} (U : Fin m → Set ℝ) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i)
    (hmesh : ∀ i, ediam (U i) ≤ ENNReal.ofReal ε) (hcost : ∑ i, ediam (U i)^t ≤ ENNReal.ofReal ε) :
    Nonempty (Certificate g α t v ε u w) := by
  obtain ⟨d,hd',hdim⟩ := DimensionStability.lower_bound_persists hα hg hK
    (v := v.toNNReal) (Real.toNNReal_pos.mpr hv) hd
  obtain ⟨c,hc',hcover⟩ := ExtensionGeometry.open_cover_persists hg hK (isOpen_iUnion ho) hc
  have hs : ∃ e : ℝ, 0 < e ∧ ∀ h K', (∀ i, RegularBranch α (h i)) → IsAttractor h K' →
      Stages.Within h g e → u ≠ w → ∃ x ∈ K', wordMap h u x ≠ wordMap h w x := by
    by_cases he : u = w
    · exact ⟨1,one_pos,fun _ _ _ _ _ hn => (hn he).elim⟩
    obtain ⟨x,hx,hne⟩ := hsep he
    obtain ⟨e,he',H⟩ := WordSeparation.attractor_inequality_persists hα hg hK hx hne
    exact ⟨e,he',fun h K' hh hK' hnear _ => H h hh hnear K' hK'⟩
  obtain ⟨e,he,hsep'⟩ := hs
  refine ⟨⟨min c (min d e),lt_min hc' (lt_min hd' he),m,U,hmesh,hcost,?_⟩⟩
  intro h K' hh hK' hnear
  exact ⟨hcover h hh (smaller hnear (min_le_left ..)) K' hK',
    hdim h hh (smaller hnear ((min_le_right ..).trans (min_le_left ..))) K' hK',
    hsep' h K' hh hK' (smaller hnear ((min_le_right ..).trans (min_le_right ..)))⟩

/-- Each finite word pair is considered in some round. -/
theorem enumerate {A : Type*} [Countable A] :
    ∃ W : ℕ → List A × List A, Function.Surjective W :=
  exists_surjective_nat _

/-- A strict lower bound v and a larger target u for each round. -/
theorem exponents {t : ℝ} (ht : 0 < t) :
    ∃ v u : ℕ → ℝ, Tendsto v atTop (𝓝 t) ∧ ∀ n, 0 < v n ∧ v n < u n ∧ u n < t := by
  let v := fun n : ℕ => t-(t/2)*(1/2:ℝ)^n
  refine ⟨v,fun n => (v n+t)/2,?_,?_⟩
  · simpa [v] using (tendsto_const_nhds (x := t)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul (t/2))
  · intro n
    have H := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := n)
    have H' : 0 < (t/2)*(1/2:ℝ)^n := by positivity
    dsimp [v]
    constructor
    · linarith [mul_le_mul_of_nonneg_left H (half_pos ht).le]
    · constructor <;> linarith

end SmoothDimensionDrop.RetainedRound
