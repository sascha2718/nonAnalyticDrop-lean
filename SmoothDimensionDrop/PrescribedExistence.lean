module

public import SmoothDimensionDrop.ExtensionConstruction
public import SmoothDimensionDrop.Reindex

@[expose] public section

/-! Existence of smooth self-conformal systems with prescribed Hausdorff dimension and
pressure zero, from the normalized extension of the linear system `x ↦ x/3 + 1/3`. -/

namespace SmoothDimensionDrop.PrescribedExistence

open Set MeasureTheory
open scoped ContDiff

/-- The one-map system `x ↦ x/3 + 1/3`. -/
noncomputable def seed : Unit → ℝ → ℝ := fun _ x => (1/3) * x + 1/3

theorem seed_mapsTo : MapsTo (fun x : ℝ => (1/3) * x + 1/3) I I := by
  rintro x ⟨h0, h1⟩
  constructor <;> linarith

theorem seed_regular (i : Unit) : RegularBranch 1 (seed i) :=
  Marker.affine_regular (by norm_num) (by norm_num) seed_mapsTo

theorem seed_smooth (i : Unit) : ContDiffOn ℝ ∞ (seed i) I := by
  unfold seed
  fun_prop

theorem seed_osc : OpenSetCondition seed := by
  refine ⟨Ioo 0 1, isOpen_Ioo, ⟨1/2, by norm_num, by norm_num⟩, subset_rfl, ?_,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rintro _ x ⟨h0, h1⟩
  constructor <;> simp only [seed] <;> linarith

theorem seed_attractor : IsAttractor seed {1/2} := by
  refine ⟨singleton_nonempty _, isCompact_singleton,
    singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [seed, image_singleton, iUnion_const]
  norm_num

/-- For every `0 < s < 1` and `t₀ > s` there is a finite system of smooth contractions of
`I` with nonvanishing derivatives and no exact overlaps whose attractor has Hausdorff
dimension `s`, zero `s`-dimensional Hausdorff measure, and pressure zero `t₀`. -/
theorem prescribed_dimension_drop (s t₀ : ℝ) (hs : 0 < s) (hs₁ : s < 1) (ht₀ : s < t₀) :
    ∃ (N : ℕ) (f : Fin N → ℝ → ℝ) (K : Set ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal s ∧ Measure.hausdorffMeasure s K = 0 ∧
      IntervalPressure f t₀ 0 := by
  have hdim₀ : dimH ({1/2} : Set ℝ) < ENNReal.ofReal s := by
    rw [dimH_singleton]
    exact ENNReal.ofReal_pos.mpr hs
  have hw (x : ℝ) (hx : x ∈ I) : (∑ i, |derivWithin (seed i) I x| ^ t₀) = (1/3) ^ t₀ := by
    have h : HasDerivAt (seed ()) (1/3 * 1) x :=
      ((hasDerivAt_id x).const_mul (1/3 : ℝ)).add_const (1/3 : ℝ)
    simp [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  have hρ : (1/3 : ℝ) ^ t₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (hs.trans ht₀)
  obtain ⟨M, G, K, hGm, hGn, hGs, hGb, hK, hno, hdim, hμ, hG⟩ :=
    ExtensionConstruction.exists_normalized_extension seed {1/2} ((1/3) ^ t₀) (1/2) one_pos
      le_rfl hs ht₀ hs₁ (by positivity) hρ (by norm_num) seed_regular seed_osc seed_attractor
      hdim₀ hw
  let F := Sum.elim seed G
  let e := (Fintype.equivFin (Unit ⊕ Fin M)).symm
  have hreg (j : Unit ⊕ Fin M) : RegularBranch 1 (F j) := by
    cases j with
    | inl i => exact seed_regular i
    | inr j => exact (hGb j).regular (hGm j) (hGn j) (by norm_num)
  have hF (j : Unit ⊕ Fin M) : ContDiffOn ℝ ∞ (F j) I := by
    cases j with
    | inl i => exact seed_smooth i
    | inr j => exact hGs j
  have hP : IntervalPressure F t₀ 0 := by
    simpa using ConformalPressure.of_transfer one_pos hreg hK (hs.trans ht₀).le one_pos
      (h := fun _ => 1) one_pos one_pos (fun _ _ => ⟨le_rfl, le_rfl⟩) fun x hx => by
        simp only [F, mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        rw [hw x (hK.subset_I hx), hG x hx]
        ring
  exact ⟨_, F ∘ e, K, fun i => hreg (e i), fun i => hF (e i),
    (Reindex.isAttractor_comp_equiv_iff F e).mpr hK,
    fun h => hno ((Reindex.hasExactOverlap_comp_equiv_iff F e).mp h), hdim, hμ,
    (Reindex.intervalPressure_comp_equiv_iff F e).mpr hP⟩

end SmoothDimensionDrop.PrescribedExistence
