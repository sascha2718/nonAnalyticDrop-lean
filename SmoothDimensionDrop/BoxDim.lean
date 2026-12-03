module

public import SmoothDimensionDrop.Vocab

@[expose] public section

/-!
# Box dimensions

Finite covers realising the covering number and the inequalities
`dim_H E ≤ lowerBoxDim E ≤ upperBoxDim E` for subsets of the line.
-/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace BoxDim

/-- A set whose external covering number at radius `ε` is finite admits a finite `ε`-cover
whose cardinality equals the covering number. -/
theorem exists_finset_isCover_card_eq {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0}
    {A : Set X} (h : Metric.externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Finset X, Metric.IsCover ε A (C : Set X) ∧
      ((C.card : ℕ∞) = Metric.externalCoveringNumber ε A) := by
  have : Nonempty {C : Set X // Metric.IsCover ε A C} := ⟨⟨A, Metric.IsCover.refl ε A⟩⟩
  obtain ⟨⟨C, hC⟩, hCeq⟩ := ENat.exists_eq_iInf
    (fun C : {C : Set X // Metric.IsCover ε A C} ↦ (C : Set X).encard)
  have hN : Metric.externalCoveringNumber ε A =
      ⨅ C : {C : Set X // Metric.IsCover ε A C}, (C : Set X).encard := by
    simp only [Metric.externalCoveringNumber, iInf_subtype]
  rw [← hN] at hCeq
  have hfin : C.Finite := Set.encard_lt_top_iff.mp (by rw [hCeq]; exact lt_top_iff_ne_top.2 h)
  refine ⟨hfin.toFinset, by simpa using hC, ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
  exact hCeq

/-- A closed ball of radius `r` in the line has diameter `2 r`. Both sides vanish when `r < 0`. -/
theorem ediam_closedBall (x : ℝ) {r : ℝ} :
    Metric.ediam (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [Real.closedBall_eq_Icc, Real.ediam_Icc]
  congr 1
  ring

/-- If `N_r(E) ≤ r^{-s}` with `r > 0` and `s ≥ 0`, then `E` is covered by finitely many
closed balls of radius `r` whose diameters satisfy `∑ diam^s ≤ 2^s`. -/
theorem exists_cover_sum_le {E : Set ℝ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (h : (Metric.externalCoveringNumber r.toNNReal E : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s))) :
    ∃ C : Finset ℝ, E ⊆ ⋃ x ∈ C, Metric.closedBall x r ∧
      ∑ x ∈ C, Metric.ediam (Metric.closedBall x r) ^ s ≤ ENNReal.ofReal (2 ^ s) := by
  have hfin : Metric.externalCoveringNumber r.toNNReal E ≠ ⊤ := by
    intro htop
    rw [htop] at h
    simp at h
  obtain ⟨C, hC, hcard⟩ := exists_finset_isCover_card_eq hfin
  refine ⟨C, ?_, ?_⟩
  · have := hC.subset_iUnion_closedBall
    simpa [Real.coe_toNNReal _ hr.le] using this
  · simp_rw [ediam_closedBall]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hC' : (C.card : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-s)) := by
      rw [← ENat.toENNReal_coe, hcard]
      exact h
    calc (C.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ s
        ≤ ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (2 * r) ^ s := by gcongr
      _ = ENNReal.ofReal (2 ^ s) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← ENNReal.ofReal_mul
          (by positivity), Real.mul_rpow zero_le_two hr.le, Real.rpow_neg hr.le]
        congr 1
        field_simp

end BoxDim

open MeasureTheory

theorem lowerBoxDim_le_upperBoxDim (E : Set ℝ) : lowerBoxDim E ≤ upperBoxDim E := by
  unfold lowerBoxDim upperBoxDim
  refine iInf₂_mono' fun s hs => ⟨s, ?_, le_rfl⟩
  exact Eventually.frequently (f := 𝓝[>] (0 : ℝ)) hs

theorem dimH_le_lowerBoxDim (E : Set ℝ) : dimH E ≤ lowerBoxDim E := by
  unfold lowerBoxDim
  refine le_iInf₂ fun s hs => ?_
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr_tendsto, hr⟩ :=
    Filter.frequently_iff_seq_forall.1 (Frequently.and_eventually (f := 𝓝[>] (0 : ℝ)) hs hpos)
  choose C hC hsum using fun k => BoxDim.exists_cover_sum_le s.2 (hr k).2 (hr k).1
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ (s : ℝ))) ?_
  have hr0 : Tendsto (fun k => ENNReal.ofReal (2 * r k)) atTop (𝓝 0) := by
    have := ((tendsto_nhdsWithin_iff.1 hr_tendsto).1).const_mul 2
    simpa using ENNReal.tendsto_ofReal this
  have hcov : ∀ k, E ⊆ ⋃ i : C k, Metric.closedBall (i : ℝ) (r k) := by
    intro k x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hC k hx)
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  have hdiam : ∀ k (i : C k),
      Metric.ediam (Metric.closedBall (i : ℝ) (r k)) ≤ ENNReal.ofReal (2 * r k) :=
    fun k i => (BoxDim.ediam_closedBall _).le
  have H := Measure.hausdorffMeasure_le_liminf_sum (X := ℝ) (ι := fun k => C k) (s : ℝ) E _
    hr0 (fun k i => Metric.closedBall (i : ℝ) (r k)) (Eventually.of_forall hdiam)
    (Eventually.of_forall hcov)
  refine H.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
  rw [Finset.sum_coe_sort (C k) (fun i => Metric.ediam (Metric.closedBall i (r k)) ^ (s : ℝ))]
  exact hsum k

end SmoothDimensionDrop
