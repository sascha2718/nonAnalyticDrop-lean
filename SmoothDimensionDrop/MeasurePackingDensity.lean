module

public import SmoothDimensionDrop.Covers
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section

/-! An upper density bound for the Hausdorff measure. If every point of a set `G ⊆ K` is the
centre of arbitrarily small balls `B` of radius `ϱ` with `μH[t] (K ∩ B) > 2 (10 ϱ) ^ t`, and
`μH[t] K < ∞`, then `μH[t] G = 0`. The proof uses the Vitali covering lemma and the outer
regularity of the finite measure `μH[t]` restricted to `K`. -/

namespace SmoothDimensionDrop.MeasurePackingDensity

open Set Filter Topology MeasureTheory Metric

variable {K G O : Set ℝ} {t : ℝ}

/-- One scale of the density argument: countably many centres `y` with radii `ϱ y ≤ δ` such
that the balls `B(y, ϱ y)` are disjoint and lie in `O`, the balls `B(y, 5 ϱ y)` cover `G`,
and `∑ diam B(y, 5 ϱ y) ^ t ≤ μH[t] (K ∩ O) / 2`. -/
theorem exists_disjoint_cover (ht : 0 ≤ t) (hO : IsOpen O) (hGO : G ⊆ O)
    (hG : ∀ y ∈ G, ∀ δ > 0, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ))
    (hK : MeasurableSet K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : Set ℝ) (ϱ : ℝ → ℝ), Countable u ∧ G ⊆ ⋃ y : u, closedBall (y : ℝ) (5 * ϱ y) ∧
      (∀ y ∈ u, ϱ y ≤ δ) ∧
      ∑' y : u, Metric.ediam (closedBall (y : ℝ) (5 * ϱ y)) ^ t ≤ μH[t] (K ∩ O) / 2 := by
  have hex : ∀ y ∈ G, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧ closedBall y ϱ ⊆ O ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ) := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO y (hGO hy)
    obtain ⟨ϱ, hϱ, hϱδ, hd⟩ := hG y hy (min δ (ε / 2)) (by positivity)
    exact ⟨ϱ, hϱ, hϱδ.trans (min_le_left _ _), (closedBall_subset_ball
      (by linarith [hϱδ.trans (min_le_right _ _)])).trans hball, hd⟩
  choose! ϱ hϱ using hex
  obtain ⟨u, huG, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    G id ϱ δ (fun a ha => (hϱ a ha).2.1) 5 (by norm_num)
  have hcount : u.Countable := hdisj.countable_of_nonempty_interior fun a ha =>
    ⟨a, ball_subset_interior_closedBall (mem_ball_self (hϱ a (huG ha)).1)⟩
  refine ⟨u, ϱ, hcount.to_subtype, fun y hy => ?_, fun y hy => (hϱ y (huG hy)).2.1, ?_⟩
  · obtain ⟨b, hb, hsub⟩ := hcov y hy
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hsub (mem_closedBall_self (hϱ y hy).1.le)⟩
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
  calc 2 * ∑' y : u, Metric.ediam (closedBall (y : ℝ) (5 * ϱ y)) ^ t
      = ∑' y : u, 2 * ENNReal.ofReal ((10 * ϱ y) ^ t) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        rw [Covers.ediam_closedBall, ENNReal.ofReal_rpow_of_nonneg (by
          linarith [(hϱ y (huG y.2)).1]) ht]
        ring_nf
    _ ≤ ∑' y : u, μH[t] (K ∩ closedBall (y : ℝ) (ϱ y)) :=
        ENNReal.tsum_le_tsum fun y => (hϱ y (huG y.2)).2.2.2.le
    _ = μH[t] (⋃ y ∈ u, K ∩ closedBall y (ϱ y)) :=
        (measure_biUnion hcount (hdisj.mono fun y => inter_subset_right)
          fun y _ => hK.inter measurableSet_closedBall).symm
    _ ≤ μH[t] (K ∩ O) := measure_mono (iUnion₂_subset fun y hy =>
        inter_subset_inter_right K (hϱ y (huG hy)).2.2.1)

/-- Upper density bound: if `μH[t] K < ∞` and every point of `G ⊆ K` is the centre of
arbitrarily small balls of radius `ϱ` with `μH[t] (K ∩ B) > 2 (10 ϱ) ^ t`, then
`μH[t] G = 0`. For every open `O ⊇ G` the disjoint covers give `2 μH[t] G ≤ μH[t] (K ∩ O)`,
and outer regularity of `μH[t]` restricted to `K` gives `2 μH[t] G ≤ μH[t] G`. -/
theorem hausdorffMeasure_eq_zero (ht : 0 ≤ t) (hK : MeasurableSet K) (hKfin : μH[t] K ≠ ⊤)
    (hGK : G ⊆ K)
    (hG : ∀ y ∈ G, ∀ δ > 0, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ)) :
    μH[t] G = 0 := by
  have : IsFiniteMeasure ((μH[t] : Measure ℝ).restrict K) := isFiniteMeasure_restrict.mpr hKfin
  have hle : 2 * μH[t] G ≤ (μH[t] : Measure ℝ).restrict K G := by
    rw [Set.measure_eq_iInf_isOpen G ((μH[t] : Measure ℝ).restrict K)]
    refine le_iInf₂ fun O hGO => le_iInf fun hO => ?_
    rw [Measure.restrict_apply' hK, inter_comm]
    choose u ϱ hcount hcov hϱ hsum using fun k : ℕ =>
      exists_disjoint_cover ht hO hGO hG hK (δ := 1 / ((k : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (10 * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10)
    have H := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun k => u k) t G _ hlim
      (fun k y => closedBall (y : ℝ) (5 * ϱ k y)) (Eventually.of_forall fun k y => by
        rw [Covers.ediam_closedBall]
        exact ENNReal.ofReal_le_ofReal (by linarith [hϱ k y y.2]))
      (Eventually.of_forall hcov)
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    exact H.trans (liminf_le_of_frequently_le' (Frequently.of_forall hsum))
  rw [Measure.restrict_apply' hK, inter_eq_left.mpr hGK, two_mul] at hle
  exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top hKfin (measure_mono hGK)) (hle.trans_eq (zero_add _).symm))

end SmoothDimensionDrop.MeasurePackingDensity
