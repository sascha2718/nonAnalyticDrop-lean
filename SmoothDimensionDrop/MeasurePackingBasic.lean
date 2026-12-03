module

public import SmoothDimensionDrop.PositiveMeasureDefs
public import SmoothDimensionDrop.ConformalPressure

@[expose] public section

/-! Basic estimates behind the packing bound: size bounds for word maps, the measure of a
cylinder image, finiteness of the Hausdorff measure of the attractor in its dimension, and a
positive lower bound for the Hausdorff content. -/

namespace SmoothDimensionDrop.MeasurePackingBasic

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- The derivative of a word map does not vanish on `I`. -/
theorem derivWithin_wordMap_ne_zero (hf : ∀ i, RegularBranch α (f i)) (w : List ι) {x : ℝ}
    (hx : x ∈ I) : derivWithin (wordMap f w) I x ≠ 0 := by
  induction w with
  | nil =>
    rw [wordMap_nil, derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
    exact one_ne_zero
  | cons i w ih =>
    rw [IntervalGeometry.word_derivative hf i w hx]
    exact mul_ne_zero ((hf i).2.2.1 _ (IntervalGeometry.word_mapsTo hf w hx)) ih

/-- The Lipschitz constant of a word map is positive. -/
theorem intervalLip_wordMap_pos (hf : ∀ i, RegularBranch α (f i)) (w : List ι) :
    0 < intervalLip (wordMap f w) :=
  (abs_pos.mpr (derivWithin_wordMap_ne_zero hf w (x := 0) ⟨le_rfl, zero_le_one⟩)).trans_le
    (ConformalPressure.derivative_le_lip (IntervalGeometry.word_contDiffOn hf w)
      ⟨le_rfl, zero_le_one⟩)

/-- A Lipschitz bound on `I` bounds the interval Lipschitz constant. -/
theorem intervalLip_le {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ c * |x - y|) : intervalLip g ≤ c := by
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
    exact h x hx y hy

/-- The Lipschitz constant of a word map decays geometrically in the length. -/
theorem intervalLip_wordMap_le_pow (hf : ∀ i, RegularBranch α (f i)) {b : ℝ} (hb : 0 ≤ b)
    (hLip : ∀ i, intervalLip (f i) ≤ b) (w : List ι) :
    intervalLip (wordMap f w) ≤ b ^ w.length :=
  intervalLip_le fun _ hx _ hy => IntervalGeometry.word_distance hf hb hLip w hx hy

/-- Bounded distortion in the form `‖f_w‖ |x - y| ≤ D |f_w x - f_w y|` on `I`. -/
theorem word_size_bounds [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (w : List ι), ∀ x ∈ I, ∀ y ∈ I,
      intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y| := by
  obtain ⟨D, hD, hc⟩ := IntervalGeometry.bounded_distortion hα hf
  refine ⟨D, hD, fun w x hx y hy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hx hy
  rw [hz', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply intervalLip_le
  intro p hp q hq
  obtain ⟨c, hc', he⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hp hq
  rw [he]
  exact mul_le_mul_of_nonneg_right (hc w c hc' z hz) (abs_nonneg _)

/-- A map that expands distances on `E` by at least `L / D` does not shrink the
`t`-dimensional Hausdorff measure by more than the factor `(L / D) ^ t`. -/
theorem le_hausdorffMeasure_image {g : ℝ → ℝ} {L D t : ℝ} (hL : 0 < L) (hD : 0 < D)
    (ht : 0 ≤ t) {E : Set ℝ} (hsize : ∀ x ∈ E, ∀ y ∈ E, L * |x - y| ≤ D * |g x - g y|) :
    ENNReal.ofReal ((L / D) ^ t) * μH[t] E ≤ μH[t] (g '' E) := by
  classical
  set h := Function.invFunOn g E
  have hh : ∀ y ∈ g '' E, h y ∈ E ∧ g (h y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hlip : LipschitzOnWith (Real.toNNReal (D / L)) h (g '' E) := by
    apply LipschitzOnWith.of_dist_le'
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨h1, e1⟩ := hh y₁ hy₁
    obtain ⟨h2, e2⟩ := hh y₂ hy₂
    have hs := hsize _ h1 _ h2
    rw [e1, e2] at hs
    rw [Real.dist_eq, Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith [mul_comm L |h y₁ - h y₂|]
  have hsub : E ⊆ h '' (g '' E) := by
    intro x hx
    refine ⟨g x, mem_image_of_mem g hx, ?_⟩
    obtain ⟨h1, e1⟩ := hh (g x) (mem_image_of_mem g hx)
    have hs := hsize _ h1 _ hx
    rw [e1, sub_self, abs_zero, mul_zero] at hs
    have h0 : |h (g x) - x| = 0 :=
      le_antisymm (by nlinarith [abs_nonneg (h (g x) - x)]) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  have key : μH[t] E ≤ ENNReal.ofReal ((D / L) ^ t) * μH[t] (g '' E) :=
    calc μH[t] E ≤ μH[t] (h '' (g '' E)) := measure_mono hsub
      _ ≤ (Real.toNNReal (D / L) : ℝ≥0∞) ^ t * μH[t] (g '' E) :=
          hlip.hausdorffMeasure_image_le ht
      _ = ENNReal.ofReal ((D / L) ^ t) * μH[t] (g '' E) := by
          rw [show ((Real.toNNReal (D / L) : ℝ≥0∞)) = ENNReal.ofReal (D / L) from rfl,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) ht]
  calc ENNReal.ofReal ((L / D) ^ t) * μH[t] E
      ≤ ENNReal.ofReal ((L / D) ^ t) * (ENNReal.ofReal ((D / L) ^ t) * μH[t] (g '' E)) := by
        gcongr
    _ = ENNReal.ofReal ((L / D) ^ t * (D / L) ^ t) * μH[t] (g '' E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = μH[t] (g '' E) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show L / D * (D / L) = 1 by field_simp, Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- The image of a cylinder: `μ (f_w '' E) ≥ (‖f_w‖ / D) ^ t μ E` for `E ⊆ I`. -/
theorem le_hausdorffMeasure_wordMap_image (hf : ∀ i, RegularBranch α (f i)) {D t : ℝ}
    (hD : 0 < D) (ht : 0 ≤ t)
    (hsize : ∀ (w : List ι), ∀ x ∈ I, ∀ y ∈ I,
      intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y|)
    (w : List ι) {E : Set ℝ} (hE : E ⊆ I) :
    ENNReal.ofReal ((intervalLip (wordMap f w) / D) ^ t) * μH[t] E ≤
      μH[t] (wordMap f w '' E) :=
  le_hausdorffMeasure_image (intervalLip_wordMap_pos hf w) hD ht
    fun x hx y hy => hsize w x (hE hx) y (hE hy)

/-- The packing bound of the implicit theorem at the exponent `t ≥ dimH K`: a finite subset
of `K` with pairwise distances greater than `3 r` has at most `(c r) ^ (-t)` points. -/
theorem card_mul_rpow_le_one {K : Set ℝ} (hK : IsCompact K) {c r₀ : ℝ}
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z|)
    {t : ℝ} (ht : 0 < t) (hdim : dimH K ≤ ENNReal.ofReal t) {r : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hc : 0 < c) (hcr : c * r < 1) (F : Finset ℝ) (hF : (F : Set ℝ) ⊆ K)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * r < |x - y|) :
    (F.card : ℝ) * (c * r) ^ t ≤ 1 := by
  have hcont : ContinuousAt (fun s : ℝ => (F.card : ℝ) * (c * r) ^ s) t :=
    continuousAt_const.mul (Real.continuousAt_const_rpow (by positivity))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hs0 : 0 < s := ht.trans hs
  have hlt : dimH K < ((s.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    hdim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr hs)
  have H := Implicit.card_mul_rpow_lt_one hK h (t := s.toNNReal) (Real.toNNReal_pos.mpr hs0)
    hlt hr hrr₀ hc hcr F hF hsep
  rw [Real.coe_toNNReal _ hs0.le] at H
  exact H.le

/-- A cover of `K` by closed balls of radius `3 r` with at most `(c r) ^ (-t)` balls. -/
theorem exists_cover_card {K : Set ℝ} (hK : IsCompact K) {c r₀ : ℝ}
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z|)
    {t : ℝ} (ht : 0 < t) (hdim : dimH K ≤ ENNReal.ofReal t) {r : ℝ} (hr : 0 < r)
    (hrr₀ : r < r₀) (hc : 0 < c) (hcr : c * r < 1) :
    ∃ C : Finset ℝ, K ⊆ ⋃ z ∈ C, Metric.closedBall z (3 * r) ∧
      (C.card : ℝ) * (c * r) ^ t ≤ 1 := by
  have hpos : 0 < (c * r) ^ t := by positivity
  have hcov := Implicit.externalCoveringNumber_le_of_forall_card_le (A := K)
    (ε := (3 * r).toNNReal) (n := ⌊((c * r) ^ t)⁻¹⌋₊) (by
      intro F hFK hFsep
      apply Nat.le_floor
      have hsep' : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * r < |x - y| := by
        intro x hx y hy hxy
        have h1 : ENNReal.ofReal (3 * r) < ENNReal.ofReal (dist x y) := by
          rw [← edist_dist]
          exact hFsep hx hy hxy
        rwa [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), Real.dist_eq] at h1
      have H := card_mul_rpow_le_one hK h ht hdim hr hrr₀ hc hcr F hFK hsep'
      rw [← one_div, le_div_iff₀ hpos]
      exact H)
  have hfin : Metric.externalCoveringNumber (3 * r).toNNReal K ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov
  obtain ⟨C, hC, hcard⟩ := BoxDim.exists_finset_isCover_card_eq hfin
  refine ⟨C, ?_, ?_⟩
  · simpa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 3 * r)] using
      hC.subset_iUnion_closedBall
  · have hle : C.card ≤ ⌊((c * r) ^ t)⁻¹⌋₊ := by
      rw [← hcard] at hcov
      exact_mod_cast hcov
    calc (C.card : ℝ) * (c * r) ^ t ≤ ((c * r) ^ t)⁻¹ * (c * r) ^ t := by
          gcongr
          exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- A cover by closed balls of radius `3 r` with `card C (c r) ^ t ≤ 1` has
`∑ diam ^ t ≤ (6 / c) ^ t`. -/
theorem sum_ediam_le {c r t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) (C : Finset ℝ)
    (hC : (C.card : ℝ) * (c * r) ^ t ≤ 1) :
    ∑ z ∈ C, Metric.ediam (Metric.closedBall z (3 * r)) ^ t ≤ ENNReal.ofReal ((6 / c) ^ t) := by
  simp_rw [BoxDim.ediam_closedBall]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he : (2 * (3 * r)) ^ t = (c * r) ^ t * (6 / c) ^ t := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [he, ← mul_assoc]
  calc (C.card : ℝ) * (c * r) ^ t * (6 / c) ^ t ≤ 1 * (6 / c) ^ t := by gcongr
    _ = (6 / c) ^ t := one_mul _

/-- The attractor has finite Hausdorff measure in its dimension. -/
theorem hausdorffMeasure_lt_top [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) {K : Set ℝ} (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t)
    (hdim : dimH K = ENNReal.ofReal t) : μH[t] K < ⊤ := by
  obtain ⟨c, hc, hcyl⟩ := IntervalGeometry.small_cylinders hα hf hK
  have h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z| := by
    intro x hx r hr hr₁
    obtain ⟨w, hw, hbi⟩ := hcyl x hx r hr hr₁
    exact ⟨wordMap f w, fun z hz => ⟨hK.wordMap_mem w hz, hw (hK.subset_I hz)⟩,
      fun y hy z hz => hbi y (hK.subset_I hy) z (hK.subset_I hz)⟩
  set r : ℕ → ℝ := fun k => 1 / ((c + 2) * (k + 1)) with hr_def
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, (c + 2) * r k ≤ 1 := fun k => by
    rw [hr_def]
    dsimp only
    rw [mul_one_div, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hr2 : ∀ k, r k < 1 := fun k => by nlinarith [hr0 k, hr1 k]
  have hcr : ∀ k, c * r k < 1 := fun k => by nlinarith [hr0 k, hr1 k]
  choose C hC hcard using fun k =>
    exists_cover_card hK.isCompact h ht hdim.le (hr0 k) (hr2 k) hc (hcr k)
  have hlim : Tendsto (fun k => ENNReal.ofReal (2 * (3 * r k))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => 2 * (3 * r k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 6 / (c + 2) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 / (c + 2))
      refine Tendsto.congr (fun k => ?_) h1
      simp only [hr_def]
      rw [div_mul_div_comm]
      ring
    simpa using ENNReal.tendsto_ofReal h2
  have hcov : ∀ k, K ⊆ ⋃ i : C k, Metric.closedBall (i : ℝ) (3 * r k) := by
    intro k x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hC k hx)
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  have H := Measure.hausdorffMeasure_le_liminf_sum (X := ℝ) (ι := fun k => C k) t K _
    hlim (fun k i => Metric.closedBall (i : ℝ) (3 * r k))
    (Eventually.of_forall fun k i => (BoxDim.ediam_closedBall _).le) (Eventually.of_forall hcov)
  refine H.trans_lt (lt_of_le_of_lt (liminf_le_of_frequently_le' (Frequently.of_forall
    fun k => ?_)) (ENNReal.ofReal_lt_top (r := (6 / c) ^ t)))
  rw [Finset.sum_coe_sort (C k) (fun i => Metric.ediam (Metric.closedBall i (3 * r k)) ^ t)]
  exact sum_ediam_le hc (hr0 k) ht.le (C k) (hcard k)

/-- Positive Hausdorff measure gives a positive lower bound for `∑ diam ^ t`
over finite covers by closed balls. -/
theorem exists_content {κ : Type*} {K : Set ℝ} {t : ℝ} (ht : 0 < t) (hpos : μH[t] K ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : Finset κ) (x r : κ → ℝ), (∀ i ∈ S, 0 ≤ r i) →
      K ⊆ ⋃ i ∈ S, Metric.closedBall (x i) (r i) → c₀ ≤ ∑ i ∈ S, (2 * r i) ^ t := by
  by_contra hcon
  push Not at hcon
  choose S x r hr hcov hsum using fun k : ℕ => hcon ((1 / ((k : ℝ) + 1)) ^ t) (by positivity)
  apply hpos
  have hterm : ∀ k, ∀ i ∈ S k, 2 * r k i ≤ 1 / ((k : ℝ) + 1) := by
    intro k i hi
    have h1 : (2 * r k i) ^ t ≤ ∑ j ∈ S k, (2 * r k j) ^ t :=
      Finset.single_le_sum (f := fun j => (2 * r k j) ^ t)
        (fun j hj => by have := hr k j hj; positivity) hi
    have h2 := h1.trans (hsum k).le
    exact (Real.rpow_le_rpow_iff (by have := hr k i hi; positivity) (by positivity) ht).mp h2
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim2 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ t)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := t) (Or.inr ht.le)
    rw [Real.zero_rpow ht.ne'] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hdiam : ∀ k (i : S k), Metric.ediam (Metric.closedBall (x k i) (r k i)) ≤
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k i
    rw [BoxDim.ediam_closedBall]
    exact ENNReal.ofReal_le_ofReal (hterm k i i.2)
  have hcov' : ∀ k, K ⊆ ⋃ i : S k, Metric.closedBall (x k i) (r k i) := by
    intro k y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov k hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi⟩
  have H := Measure.hausdorffMeasure_le_liminf_sum (X := ℝ) (ι := fun k => S k) t K _ hlim
    (fun k i => Metric.closedBall (x k i) (r k i)) (Eventually.of_forall hdiam)
    (Eventually.of_forall hcov')
  refine le_antisymm (H.trans ?_) (zero_le)
  rw [← hlim2.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
  rw [Finset.sum_coe_sort (S k) (fun i => Metric.ediam (Metric.closedBall (x k i) (r k i)) ^ t)]
  calc ∑ i ∈ S k, Metric.ediam (Metric.closedBall (x k i) (r k i)) ^ t
      = ∑ i ∈ S k, ENNReal.ofReal ((2 * r k i) ^ t) := Finset.sum_congr rfl fun i hi => by
        rw [BoxDim.ediam_closedBall,
          ENNReal.ofReal_rpow_of_nonneg (by have := hr k i hi; positivity) ht.le]
    _ = ENNReal.ofReal (∑ i ∈ S k, (2 * r k i) ^ t) :=
        (ENNReal.ofReal_sum_of_nonneg fun i hi => by have := hr k i hi; positivity).symm
    _ ≤ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ t) := ENNReal.ofReal_le_ofReal (hsum k).le

end SmoothDimensionDrop.MeasurePackingBasic
