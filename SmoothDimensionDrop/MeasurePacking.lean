module

public import SmoothDimensionDrop.PositiveMeasureDefs
public import SmoothDimensionDrop.MeasurePackingRegular

@[expose] public section

/-! Positive Hausdorff measure in the dimension gives Ahlfors regularity, in the form of a
packing bound for disjoint cylinders. -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- If the attractor has positive Hausdorff measure in its dimension `t`, then disjoint
cylinders satisfy the packing bound at the exponent `t`. -/
theorem exists_packing (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : Measure.hausdorffMeasure t K ≠ 0) : ∃ C : ℝ, 0 < C ∧ Packing f K t C := by
  have hfin := MeasurePackingBasic.hausdorffMeasure_lt_top hα hf hK ht hdim
  obtain ⟨M, hM, hreg⟩ := MeasurePackingRegular.exists_upper_regular hα hf hK ht hdim hpos
  obtain ⟨D, hD, hsize⟩ := MeasurePackingBasic.word_size_bounds hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  set m := (μH[t] K).toReal with hm_def
  have hm : 0 < m := ENNReal.toReal_pos hpos hfin.ne
  refine ⟨M * D ^ t / m, by positivity, ?_⟩
  intro S x R lam hlam hR hS hsub hdisj
  have hmeas : ∀ W ∈ S, MeasurableSet (wordMap f W '' K) := fun W _ =>
    (hK.isCompact.image_of_continuousOn ((IntervalGeometry.word_contDiffOn hf W).continuousOn.mono
      hK.subset_I)).isClosed.measurableSet
  have hU : (⋃ W ∈ S, wordMap f W '' K) ⊆ K ∩ Metric.closedBall x R :=
    iUnion₂_subset fun W hW => subset_inter
      (by rintro _ ⟨y, hy, rfl⟩; exact hK.wordMap_mem W hy) (hsub W hW)
  have h1 : ∑ W ∈ S, μH[t] (wordMap f W '' K) ≤ ENNReal.ofReal (M * R ^ t) := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact (measure_mono hU).trans (hreg x R hR)
  have h2 : ∀ W ∈ S, ENNReal.ofReal ((lam / D) ^ t * m) ≤ μH[t] (wordMap f W '' K) := by
    intro W hW
    calc ENNReal.ofReal ((lam / D) ^ t * m) = ENNReal.ofReal ((lam / D) ^ t) * μH[t] K := by
          rw [ENNReal.ofReal_mul (by positivity), hm_def, ENNReal.ofReal_toReal hfin.ne]
      _ ≤ ENNReal.ofReal ((intervalLip (wordMap f W) / D) ^ t) * μH[t] K := by
          gcongr
          exact hS W hW
      _ ≤ μH[t] (wordMap f W '' K) :=
          MeasurePackingBasic.le_hausdorffMeasure_wordMap_image hf hD0 ht.le hsize W hK.subset_I
  have h3 : ENNReal.ofReal (S.card * ((lam / D) ^ t * m)) ≤ ENNReal.ofReal (M * R ^ t) :=
    calc ENNReal.ofReal (S.card * ((lam / D) ^ t * m))
        = ∑ _W ∈ S, ENNReal.ofReal ((lam / D) ^ t * m) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ W ∈ S, μH[t] (wordMap f W '' K) := Finset.sum_le_sum h2
      _ ≤ _ := h1
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  rw [Real.div_rpow hlam.le hD0.le] at h4
  have hDt : 0 < D ^ t := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  calc (S.card : ℝ) * lam ^ t * m = S.card * (lam ^ t / D ^ t * m) * D ^ t := by
        field_simp
    _ ≤ M * R ^ t * D ^ t := by gcongr
    _ = M * D ^ t * R ^ t := by ring

end SmoothDimensionDrop.PositiveMeasure
