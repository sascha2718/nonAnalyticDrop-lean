module

public import SmoothDimensionDrop.MeasurePackingBasic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! An upper density bound for the Hausdorff measure. If every point of a set `G ⊆ K` is the
centre of arbitrarily small balls `B` of radius `ϱ` with `μH[t] (K ∩ B) > 2 (10 ϱ) ^ t`, and
`μH[t] K < ∞`, then `μH[t] G = 0`. The proof uses the Vitali covering lemma and the outer
regularity of the finite measure `μH[t]` restricted to `K`. -/

namespace SmoothDimensionDrop.MeasurePackingDensity

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {K G O : Set ℝ} {t : ℝ}

/-- One scale of the density argument: a countable disjoint family of balls of radius at
most `δ` inside `O` whose fivefold enlargements cover `G`. -/
theorem exists_disjoint_cover (hO : IsOpen O) (hGO : G ⊆ O)
    (hG : ∀ y ∈ G, ∀ δ > 0, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ))
    (hK : MeasurableSet K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : Set ℝ) (ϱ : ℝ → ℝ), u.Countable ∧ G ⊆ ⋃ y ∈ u, closedBall y (5 * ϱ y) ∧
      (∀ y ∈ u, 0 < ϱ y ∧ ϱ y ≤ δ) ∧
      2 * ∑' y : u, ENNReal.ofReal ((10 * ϱ y) ^ t) ≤ μH[t] (K ∩ O) := by
  have hex : ∀ y, ∃ ϱ, y ∈ G → 0 < ϱ ∧ ϱ ≤ δ ∧ closedBall y ϱ ⊆ O ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ) := by
    intro y
    by_cases hy : y ∈ G
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO y (hGO hy)
      obtain ⟨ϱ, hϱ, hϱδ, hd⟩ := hG y hy (min δ (ε / 2)) (by positivity)
      refine ⟨ϱ, fun _ => ⟨hϱ, hϱδ.trans (min_le_left _ _), ?_, hd⟩⟩
      exact (closedBall_subset_ball (by linarith [hϱδ.trans (min_le_right _ _)])).trans hball
    · exact ⟨0, fun h => absurd h hy⟩
  choose ϱ hϱ using hex
  obtain ⟨u, huG, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    G id ϱ δ (fun a ha => (hϱ a ha).2.1) 5 (by norm_num)
  have hcount : u.Countable := hdisj.countable_of_nonempty_interior fun a ha =>
    ⟨a, ball_subset_interior_closedBall (mem_ball_self (hϱ a (huG ha)).1)⟩
  refine ⟨u, ϱ, hcount, fun y hy => ?_, fun y hy => ⟨(hϱ y (huG hy)).1, (hϱ y (huG hy)).2.1⟩,
    ?_⟩
  · obtain ⟨b, hb, hsub⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨b, hb, hsub (mem_closedBall_self (hϱ y hy).1.le)⟩
  · have hdisj' : u.PairwiseDisjoint fun y => K ∩ closedBall y (ϱ y) :=
      hdisj.mono fun y => inter_subset_right
    calc 2 * ∑' y : u, ENNReal.ofReal ((10 * ϱ y) ^ t)
        = ∑' y : u, 2 * ENNReal.ofReal ((10 * ϱ y) ^ t) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' y : u, μH[t] (K ∩ closedBall (y : ℝ) (ϱ y)) :=
          ENNReal.tsum_le_tsum fun y => (hϱ y (huG y.2)).2.2.2.le
      _ = μH[t] (⋃ y ∈ u, K ∩ closedBall y (ϱ y)) :=
          (measure_biUnion hcount hdisj' fun y _ => hK.inter measurableSet_closedBall).symm
      _ ≤ μH[t] (K ∩ O) := measure_mono (iUnion₂_subset fun y hy =>
          inter_subset_inter_right K (hϱ y (huG hy)).2.2.1)

/-- The density estimate for one open neighbourhood: `2 μH[t] G ≤ μH[t] (K ∩ O)`. -/
theorem two_mul_le (hO : IsOpen O) (hGO : G ⊆ O)
    (hG : ∀ y ∈ G, ∀ δ > 0, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ))
    (hK : MeasurableSet K) (ht : 0 ≤ t) : 2 * μH[t] G ≤ μH[t] (K ∩ O) := by
  choose u ϱ hcount hcov hϱ hsum using fun k : ℕ =>
    exists_disjoint_cover hO hGO hG hK (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  have : ∀ k, Countable (u k) := fun k => (hcount k).to_subtype
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (10 * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hdiam : ∀ k (y : u k), Metric.ediam (closedBall (y : ℝ) (5 * ϱ k y)) ≤
      ENNReal.ofReal (10 * (1 / ((k : ℝ) + 1))) := by
    intro k y
    rw [BoxDim.ediam_closedBall]
    exact ENNReal.ofReal_le_ofReal (by have := (hϱ k y y.2).2; linarith)
  have hcov' : ∀ k, G ⊆ ⋃ y : u k, closedBall (y : ℝ) (5 * ϱ k y) := by
    intro k y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov k hy)
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hyz⟩
  have H := Measure.hausdorffMeasure_le_liminf_tsum (X := ℝ) (ι := fun k => u k) t G _ hlim
    (fun k y => closedBall (y : ℝ) (5 * ϱ k y)) (Eventually.of_forall hdiam)
    (Eventually.of_forall hcov')
  have hb : ∀ k, ∑' y : u k, Metric.ediam (closedBall (y : ℝ) (5 * ϱ k y)) ^ t ≤
      μH[t] (K ∩ O) / 2 := by
    intro k
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
    refine le_trans (le_of_eq ?_) (hsum k)
    congr 1
    refine tsum_congr fun y => ?_
    have := (hϱ k y y.2).1
    rw [BoxDim.ediam_closedBall, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht]
    ring_nf
  have hG2 := H.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))
  calc 2 * μH[t] G ≤ 2 * (μH[t] (K ∩ O) / 2) := by gcongr
    _ = μH[t] (K ∩ O) := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- Upper density bound: if `μH[t] K < ∞` and every point of `G ⊆ K` is the centre of
arbitrarily small balls of radius `ϱ` with `μH[t] (K ∩ B) > 2 (10 ϱ) ^ t`, then
`μH[t] G = 0`. -/
theorem hausdorffMeasure_eq_zero (ht : 0 ≤ t) (hK : MeasurableSet K) (hKfin : μH[t] K ≠ ⊤)
    (hGK : G ⊆ K)
    (hG : ∀ y ∈ G, ∀ δ > 0, ∃ ϱ, 0 < ϱ ∧ ϱ ≤ δ ∧
      2 * ENNReal.ofReal ((10 * ϱ) ^ t) < μH[t] (K ∩ closedBall y ϱ)) :
    μH[t] G = 0 := by
  set ν := (μH[t] : Measure ℝ).restrict K
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hKfin
  have hνG : ν G = μH[t] G := by
    rw [Measure.restrict_apply' hK, inter_eq_left.mpr hGK]
  have hle : 2 * μH[t] G ≤ ν G := by
    rw [Set.measure_eq_iInf_isOpen G ν]
    refine le_iInf₂ fun O hGO => le_iInf fun hO => ?_
    rw [Measure.restrict_apply' hK, inter_comm]
    exact two_mul_le hO hGO hG hK ht
  have h2 : 2 * μH[t] G ≤ μH[t] G := hνG ▸ hle
  have hfin : μH[t] G ≠ ⊤ := ne_top_of_le_ne_top hKfin (measure_mono hGK)
  by_contra h0
  have hlt := ENNReal.lt_add_right hfin h0
  rw [← two_mul] at hlt
  exact absurd h2 (not_le.mpr hlt)

end SmoothDimensionDrop.MeasurePackingDensity
