module

public import SmoothDimensionDrop.MeasurePackingRegular
public import SmoothDimensionDrop.PositiveMeasureDefs

@[expose] public section

/-! Positive Hausdorff measure in the dimension gives Ahlfors regularity, in the form of a
packing bound for disjoint cylinders. -/

namespace SmoothDimensionDrop.PositiveMeasure

open Set MeasureTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- If the attractor has positive Hausdorff measure in its dimension `t`, then disjoint
cylinders satisfy the packing bound at the exponent `t`. -/
theorem exists_packing (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t)
    (hpos : Measure.hausdorffMeasure t K ≠ 0) : ∃ C : ℝ, Packing f K t C := by
  have hfin := MeasurePackingBasic.hausdorffMeasure_ne_top hα hf hK ht hdim
  obtain ⟨M, hM, hreg⟩ := MeasurePackingRegular.exists_upper_regular hα hf hK ht hdim hpos
  obtain ⟨c, hc, himg⟩ := MeasurePackingBasic.exists_le_hausdorffMeasure_image hα hf ht.le
  have hm : 0 < (μH[t] K).toReal := ENNReal.toReal_pos hpos hfin
  refine ⟨M / (c * (μH[t] K).toReal), fun S x R lam hlam hR hS hsub hdisj => ?_⟩
  have h : ENNReal.ofReal (S.card * (c * lam ^ t * (μH[t] K).toReal)) ≤
      ENNReal.ofReal (M * R ^ t) :=
    calc ENNReal.ofReal (S.card * (c * lam ^ t * (μH[t] K).toReal))
        = ∑ _W ∈ S, ENNReal.ofReal (c * lam ^ t) * μH[t] K := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
      _ ≤ ∑ W ∈ S, μH[t] (wordMap f W '' K) := Finset.sum_le_sum fun W hW =>
          le_trans (by gcongr; exact hS W hW) (himg W hK.subset_I)
      _ = μH[t] (⋃ W ∈ S, wordMap f W '' K) := (measure_biUnion_finset hdisj fun W _ =>
          (hK.isCompact.image_of_continuousOn ((IntervalGeometry.word_contDiffOn hf
            W).continuousOn.mono hK.subset_I)).isClosed.measurableSet).symm
      _ ≤ μH[t] (K ∩ Metric.closedBall x R) := measure_mono (iUnion₂_subset fun W hW =>
          subset_inter (image_subset_iff.2 fun _ hy => hK.wordMap_mem W hy) (hsub W hW))
      _ ≤ _ := hreg x R hR
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end SmoothDimensionDrop.PositiveMeasure
