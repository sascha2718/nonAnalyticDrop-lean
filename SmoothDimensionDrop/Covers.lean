module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

/-! Covers of subsets of the line: finite covers from bounds on separated subsets, and bounds
for the Hausdorff measure from covers. -/

namespace SmoothDimensionDrop.Covers

open Filter Topology MeasureTheory
open scoped ENNReal

/-- A closed ball of radius `r` in the line has diameter `2 r`. Both sides vanish when `r < 0`. -/
theorem ediam_closedBall (x : ℝ) {r : ℝ} :
    Metric.ediam (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [Real.closedBall_eq_Icc, Real.ediam_Icc]
  congr 1
  ring

/-- If the finite subsets of `A` whose points are more than `r ≥ 0` apart have at most `n`
points, then `A` lies within distance `r` of a set of at most `n` points. -/
theorem exists_cover {A : Set ℝ} {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (h : ∀ F : Finset ℝ, ↑F ⊆ A → (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < |x - y|) → F.card ≤ n) :
    ∃ Z : Finset ℝ, Z.card ≤ n ∧ ∀ x ∈ A, ∃ z ∈ Z, |x - z| ≤ r := by
  have hP : Metric.packingNumber r.toNNReal A ≤ n := by
    refine iSup₂_le fun C hCA => iSup_le fun hC => ?_
    by_contra! hlt
    obtain ⟨C', hC'C, hC'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hfin := Set.finite_of_encard_eq_coe (k := n + 1) (by simpa using hC')
    rw [hfin.encard_eq_coe_toFinset_card] at hC'
    have := h hfin.toFinset (by simpa using hC'C.trans hCA) fun x hx y hy hxy => by
      simpa [edist_dist, Real.dist_eq, hr] using
        hC (hC'C (by simpa using hx)) (hC'C (by simpa using hy)) hxy
    norm_cast at hC'
    omega
  have hne := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hP
  have hfin := Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hne).trans_ne hne)
  refine ⟨hfin.toFinset, ?_, fun x hx => ?_⟩
  · have := (Metric.encard_maximalSeparatedSet hne).trans_le hP
    rw [hfin.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  · obtain ⟨z, hz, hxz⟩ := Metric.isCover_maximalSeparatedSet hne hx
    exact ⟨z, by simpa using hz, by simpa [edist_dist, Real.dist_eq, hr] using hxz⟩

/-- If `E` lies within distance `r` of a set of `N` points with `N r ^ t ≤ C` for arbitrarily
small `r > 0`, then `μH[t] E` is finite. -/
theorem hausdorffMeasure_ne_top {E : Set ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (h : ∃ᶠ r in 𝓝[>] 0, ∃ Z : Finset ℝ, Z.card * r ^ t ≤ C ∧ ∀ x ∈ E, ∃ z ∈ Z, |x - z| ≤ r) :
    μH[t] E ≠ ⊤ := by
  obtain ⟨r, hr0, hr⟩ := frequently_iff_seq_forall.1 (h.and_eventually self_mem_nhdsWithin)
  choose Z hZ hcov using fun k => (hr k).1
  have hlim : Tendsto (fun k => ENNReal.ofReal (2 * r k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_nhdsWithin_iff.1 hr0).1.const_mul 2)
  refine ((Measure.hausdorffMeasure_le_liminf_sum (ι := fun k => Z k) t E _ hlim
    (fun k z => Metric.closedBall (z : ℝ) (r k))
    (Eventually.of_forall fun k z => (ediam_closedBall _).le)
    (Eventually.of_forall fun k x hx => ?_)).trans_lt ((liminf_le_of_frequently_le'
      (Frequently.of_forall fun k => ?_)).trans_lt (ENNReal.ofReal_lt_top (r := 2 ^ t * C)))).ne
  · simpa [Real.dist_eq] using hcov k x hx
  · rw [Finset.sum_coe_sort (Z k) fun z => Metric.ediam (Metric.closedBall z (r k)) ^ t]
    simp_rw [ediam_closedBall]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (by linarith [(hr k).2]) ht,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow zero_le_two (hr k).2.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hZ k) (by positivity)

/-- Countable covers whose `q`-dimensional costs tend to zero show that the `q`-dimensional
Hausdorff measure vanishes. The diameters are bounded by the costs. -/
theorem hausdorffMeasure_eq_zero_of_covers {q : ℝ} (hq : 0 < q) {s : Set ℝ} {κ : ℕ → Type*}
    [∀ n, Countable (κ n)] (t : ∀ n, κ n → Set ℝ) (hcov : ∀ n, s ⊆ ⋃ i, t n i)
    {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (hsum : ∀ n, ∑' i, Metric.ediam (t n i) ^ q ≤ c n) :
    μH[q] s = 0 := by
  have hdiam (n : ℕ) (i : κ n) : Metric.ediam (t n i) ≤ c n ^ q⁻¹ :=
    (ENNReal.rpow_rpow_inv hq.ne' _).symm.trans_le
      (ENNReal.rpow_le_rpow ((ENNReal.le_tsum i).trans (hsum n)) (inv_nonneg.2 hq.le))
  refine le_antisymm ?_ zero_le
  calc μH[q] s ≤ liminf (fun n => ∑' i, Metric.ediam (t n i) ^ q) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum q s _
          (by simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] using hc.ennrpow_const q⁻¹) t
          (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
    _ ≤ liminf c atTop := liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := hc.liminf_eq

end SmoothDimensionDrop.Covers
