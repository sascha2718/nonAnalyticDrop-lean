module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Basic estimates behind the packing bound: the measure of a cylinder image, finiteness of the
Hausdorff measure of the attractor in its dimension, and a positive lower bound for the
Hausdorff content. -/

namespace SmoothDimensionDrop.MeasurePackingBasic

open Set Filter Topology MeasureTheory IntervalGeometry
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ}

/-- Cylinder images shrink the Hausdorff measure by at most a constant multiple of
`‖f_w‖ ^ t`: `μ (f_w '' E) ≥ c ‖f_w‖ ^ t μ E` for `E ⊆ I`. -/
theorem exists_le_hausdorffMeasure_image (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : List ι) {E : Set ℝ}, E ⊆ I →
      ENNReal.ofReal (c * intervalLip (wordMap f w) ^ t) * μH[t] E ≤
        μH[t] (wordMap f w '' E) := by
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(D ^ t)⁻¹, by positivity, fun w E hE => ?_⟩
  have hL := intervalLip_pos (fun i => (hf i).c1Branch) w
  have hA : AntilipschitzWith (D / intervalLip (wordMap f w)).toNNReal
      (fun x : E => wordMap f w x) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]
    exact lip_mul_le hf hdist w (hE x.2) (hE y.2)
  have h := hA.le_hausdorffMeasure_image ht univ
  rw [image_univ, ← image_eq_range, ← isometry_subtype_coe.hausdorffMeasure_image (Or.inl ht),
    image_univ, Subtype.range_coe, show ((D / intervalLip (wordMap f w)).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (D / intervalLip (wordMap f w)) from rfl,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ht] at h
  calc ENNReal.ofReal ((D ^ t)⁻¹ * intervalLip (wordMap f w) ^ t) * μH[t] E
      ≤ ENNReal.ofReal ((D ^ t)⁻¹ * intervalLip (wordMap f w) ^ t) *
          (ENNReal.ofReal ((D / intervalLip (wordMap f w)) ^ t) * μH[t] (wordMap f w '' E)) := by
        gcongr
    _ = μH[t] (wordMap f w '' E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hD0.le hL.le]
        field_simp
        simp

/-- The attractor has finite Hausdorff measure in its dimension. -/
theorem hausdorffMeasure_ne_top (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) {K : Set ℝ}
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) :
    μH[t] K ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_cover hα hf hK ht.le hdim.le
  exact Covers.hausdorffMeasure_ne_top ht.le (Eventually.frequently (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr using hC r hr.1 hr.2.le))

/-- Positive Hausdorff measure gives a positive lower bound for `∑ diam ^ t`
over finite covers by closed balls. -/
theorem exists_content {κ : Type*} {K : Set ℝ} {t : ℝ} (ht : 0 < t) (hpos : μH[t] K ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : Finset κ) (x r : κ → ℝ), (∀ i ∈ S, 0 ≤ r i) →
      K ⊆ ⋃ i ∈ S, Metric.closedBall (x i) (r i) → c₀ ≤ ∑ i ∈ S, (2 * r i) ^ t := by
  by_contra! hcon
  choose S x r hr hcov hsum using fun k : ℕ => hcon ((1 / ((k : ℝ) + 1)) ^ t) (by positivity)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ t) atTop (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos ht] using (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).ennrpow_const t
  refine hpos (Covers.hausdorffMeasure_eq_zero_of_covers ht
    (fun k (i : S k) => Metric.closedBall (x k i) (r k i)) (fun k y hy => ?_) hlim fun k => ?_)
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov k hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩
  rw [tsum_fintype,
    Finset.sum_coe_sort (S k) fun i => Metric.ediam (Metric.closedBall (x k i) (r k i)) ^ t]
  calc ∑ i ∈ S k, Metric.ediam (Metric.closedBall (x k i) (r k i)) ^ t
      = ENNReal.ofReal (∑ i ∈ S k, (2 * r k i) ^ t) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i hi => by have := hr k i hi; positivity]
        exact Finset.sum_congr rfl fun i hi => by
          rw [Covers.ediam_closedBall,
            ENNReal.ofReal_rpow_of_nonneg (by linarith [hr k i hi]) ht.le]
    _ ≤ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ t) := ENNReal.ofReal_le_ofReal (hsum k).le
    _ = _ := (ENNReal.ofReal_rpow_of_nonneg (by positivity) ht.le).symm

end SmoothDimensionDrop.MeasurePackingBasic
