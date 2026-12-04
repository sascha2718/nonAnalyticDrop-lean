module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Translation parameters and block energies

We compare two values of a single translation coordinate with all other coordinates
held fixed. Finite energy of the image of a product measure on block sequences bounds the
Hausdorff dimension from below.
-/

namespace SmoothDimensionDrop.TranslationEnergy

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Uniform variation in the selected translation coordinate. -/
def TailBound (r s t x y : ℝ) : Prop := |y - x| ≤ |t - s| / (1 - r)

/-- Signed variation at the first differing symbols. The first branch uses the
selected coordinate and the second branch holds its translation fixed. -/
theorem firstDiscrepancy_slope {r s t x₁ x₂ y₁ y₂ a b : ℝ}
    (hr : 0 ≤ r) (hst : s ≤ t)
    (hx : TailBound r s t x₁ x₂) (hy : TailBound r s t y₁ y₂) :
    (1 - 2 * r / (1 - r)) * (t - s) ≤
      ((r*x₂+a+t) - (r*y₂+b)) - ((r*x₁+a+s) - (r*y₁+b)) := by
  unfold TailBound at hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hx hy
  linear_combination mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hr +
    mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hr

/-- Finite Riesz energy of a measure charging a set forces the Hausdorff
dimension of that set to be at least the exponent. The kernel takes value
infinity on the diagonal when the exponent is positive. -/
theorem le_dimH_of_finite_energy {μ : Measure ℝ} [SFinite μ] {K : Set ℝ}
    (hK : 0 < μ K) (u : ℝ≥0)
    (hE : (∫⁻ x, ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂μ ∂μ) < ∞) :
    (u : ℝ≥0∞) ≤ dimH K := by
  let P (x : ℝ) : ℝ≥0∞ := ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂μ
  have hmeas : Measurable P := Measurable.lintegral_prod_right' (f := fun xy : ℝ × ℝ =>
    edist xy.1 xy.2 ^ (-(u : ℝ))) (by fun_prop)
  let U (n : ℕ) : Set ℝ := {x | P x ≤ (n : ℝ≥0∞) + 1}
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_le hmeas measurable_const
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ (K ∩ U n) := by
    by_contra! h
    have hz := measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))
    have hc : K ≤ᵐ[μ] ⋃ n, K ∩ U n := by
      filter_upwards [ae_lt_top hmeas hE.ne] with x hx hxK
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
      exact mem_iUnion.mpr ⟨n, hxK, hn.le.trans (le_self_add)⟩
    exact (not_le.mpr hK) ((measure_mono_ae hc).trans hz.le)
  let c : ℝ≥0∞ := (n : ℝ≥0∞) + 1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hc' : c ≠ ∞ := by simp [c]
  let ν : Measure ℝ := c⁻¹ • μ.restrict (U n)
  have hν : ν ≤ μH[(u : ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ 1 zero_lt_one
    intro A _
    rw [show ν A = c⁻¹ * μ (A ∩ U n) by
      simp [ν, Measure.smul_apply, Measure.restrict_apply' (hU n)]]
    rcases (A ∩ U n).eq_empty_or_nonempty with h | ⟨x, hxA, hxU⟩
    · simp [h]
    apply (ENNReal.inv_mul_le_iff hc hc').mpr
    refine (measure_mono inter_subset_left).trans ?_
    apply (ENNReal.div_le_iff_le_mul (Or.inr hc') (Or.inr hc)).mp
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.rpow_neg, ← setLIntegral_const]
    refine (setLIntegral_mono (g := fun y => edist x y ^ (-(u : ℝ))) (by fun_prop)
      (fun y hy => ?_)).trans ((setLIntegral_le_lintegral A _).trans hxU)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
      (Metric.edist_le_ediam_of_mem hxA hy) u.coe_nonneg)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hνK : 0 < ν K := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (hU n)]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hc') hn.ne'
  exact (hνK.trans_le (hν K)).ne'

/-- Block weights `w ≤ 1` with `∑ w > 1` give dimension at least `u` for almost every
parameter if every pair of block sequences whose first difference is at block `j` has
integrated energy at most `C` times the product of the inverse weights of the first `j`
blocks. The proof integrates against the infinite product of the block law `w / ∑ w`. -/
theorem ae_dimH_of_blockWeights {Θ B : Type*} [MeasurableSpace Θ] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μΘ : Measure Θ) [SFinite μΘ]
    (w : B → ℝ≥0) (hw : ∀ b, 0 < w b) (hw' : ∀ b, w b ≤ 1) (hZ : 1 < ∑ b, w b)
    (π : Θ → (ℕ → B) → ℝ) (hπ : Measurable (Function.uncurry π))
    (K : Θ → Set ℝ) (hK : ∀ z, MeasurableSet (K z)) (hmem : ∀ z x, π z x ∈ K z)
    (u : ℝ≥0) {C : ℝ≥0∞} (hC : C < ∞)
    (hpair : ∀ j (x y : ℕ → B), (∀ i : Fin j, x i = y i) → x j ≠ y j →
      (∫⁻ z, edist (π z x) (π z y) ^ (-(u : ℝ)) ∂μΘ) ≤ C * ∏ i : Fin j, (w (x i) : ℝ≥0∞)⁻¹) :
    ∀ᵐ z ∂μΘ, (u : ℝ≥0∞) ≤ dimH (K z) := by
  classical
  have hZ0 : (∑ b, w b) ≠ 0 := (zero_lt_one.trans hZ).ne'
  let p := PMF.ofFintype (fun b => ((w b / ∑ i, w i : ℝ≥0) : ℝ≥0∞)) (by
    norm_cast; rw [← Finset.sum_div, div_self hZ0])
  have hp (b : B) : p.toMeasure {b} = ((w b / ∑ i, w i : ℝ≥0) : ℝ≥0∞) :=
    p.toMeasure_apply_singleton b (measurableSet_singleton _)
  let ν := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let q : ℝ≥0∞ := ((∑ b, w b)⁻¹ : ℝ≥0)
  have hq : q < 1 := ENNReal.coe_lt_one_iff.2 (inv_lt_one_of_one_lt₀ hZ)
  have hpq (b : B) : p.toMeasure {b} ≤ q := by
    rw [hp, ENNReal.coe_le_coe, div_eq_mul_inv]
    exact mul_le_of_le_one_left zero_le (hw' b)
  let cyl {j : ℕ} (v : Fin j → B) : Set (ℕ → B) := {x | ∀ i : Fin j, x i = v i}
  have hcyl (j : ℕ) (v : Fin j → B) :
      MeasurableSet (cyl v) ∧ ν (cyl v) = ∏ i, p.toMeasure {v i} := by
    let t (i : ℕ) : Set B := if h : i < j then {v ⟨i,h⟩} else univ
    have hset : cyl v = Set.pi (Finset.range j) t := by
      ext x
      exact ⟨fun h i hi => by simpa [t, Finset.mem_range.mp hi] using h ⟨i,Finset.mem_range.mp hi⟩,
        fun h i => by simpa [t, i.isLt] using h i (Finset.mem_range.mpr i.isLt)⟩
    have ht (i : ℕ) (_ : i ∈ Finset.range j) : MeasurableSet (t i) := by
      unfold t; split_ifs <;> simp
    rw [hset, Measure.infinitePi_pi _ ht, Finset.prod_fin_eq_prod_range]
    exact ⟨.pi (Finset.range j).countable_toSet ht,
      Finset.prod_congr rfl fun i hi => by simp [t, Finset.mem_range.mp hi]⟩
  have : NullSingletonClass ν := by
    refine ⟨fun x => nonpos_iff_eq_zero.mp (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) fun j => ?_)⟩
    refine (measure_mono (t := cyl fun i : Fin j => x i) (by rintro _ rfl i; rfl)).trans ?_
    rw [(hcyl j _).2]
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin j))) fun i _ => hpq (x i)
  have hcoll : ∑ b, (w b : ℝ≥0∞)⁻¹ * p.toMeasure {b} ^ 2 = q := by
    simp_rw [hp, ← ENNReal.coe_inv (hw _).ne', ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ← ENNReal.ofNNReal_finsetSum, q, ENNReal.coe_inj]
    have (b : B) : (w b)⁻¹ * (w b / ∑ i, w i) ^ 2 = w b / (∑ i, w i) ^ 2 := by
      field_simp [(hw b).ne']
    simp_rw [this, ← Finset.sum_div]
    field_simp
  let k (z : Θ) (q : (ℕ → B) × (ℕ → B)) := edist (π z q.1) (π z q.2) ^ (-(u : ℝ))
  have hk : Measurable (Function.uncurry k) :=
    ((hπ.comp (measurable_fst.prodMk measurable_snd.fst)).edist
      (hπ.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const _
  let term (j : ℕ) (v : Fin j → B) :=
    (cyl v ×ˢ cyl v).indicator fun _ => C * ∏ i, (w (v i) : ℝ≥0∞)⁻¹
  have hterm (j : ℕ) (v : Fin j → B) : Measurable (term j v) :=
    measurable_const.indicator ((hcyl j v).1.prod (hcyl j v).1)
  have hne : ∀ᵐ q ∂ν.prod ν, q.1 ≠ q.2 :=
    (Measure.ae_prod_iff_ae_ae measurableSet_diagonal.compl).mpr
      (ae_of_all _ fun x => (ν.ae_ne x).mono fun y hy => Ne.symm hy)
  have hE : (∫⁻ z, ∫⁻ q, k z q ∂ν.prod ν ∂μΘ) < ∞ := calc
    _ = ∫⁻ q, ∫⁻ z, k z q ∂μΘ ∂ν.prod ν := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ ∫⁻ q, ∑' j, ∑ v : Fin j → B, term j v q ∂ν.prod ν := by
      refine lintegral_mono_ae (hne.mono fun q hq => ?_)
      have hex : ∃ j, q.1 j ≠ q.2 j := by simpa [funext_iff] using hq
      obtain ⟨j, hj, hmin⟩ : ∃ j, q.1 j ≠ q.2 j ∧ ∀ i : Fin j, q.1 i = q.2 i :=
        ⟨_, Nat.find_spec hex, fun i => not_not.mp (Nat.find_min hex i.isLt)⟩
      calc _ ≤ term j (fun i => q.1 i) q := by
            have hq : q ∈ cyl (fun i : Fin j => q.1 i) ×ˢ cyl (fun i : Fin j => q.1 i) :=
              ⟨fun _ => rfl, fun i => (hmin i).symm⟩
            simpa only [term, indicator_of_mem hq] using hpair j q.1 q.2 hmin hj
        _ ≤ _ := (Finset.single_le_sum (f := fun v => term j v q) (fun _ _ => zero_le)
            (Finset.mem_univ _)).trans
            (ENNReal.le_tsum (f := fun j => ∑ v, term j v q) j)
    _ = ∑' j, ∑ v : Fin j → B, (C * ∏ i, (w (v i) : ℝ≥0∞)⁻¹) * ν (cyl v) ^ 2 := by
      rw [lintegral_tsum fun j => (Finset.measurable_sum _ fun v _ => hterm j v).aemeasurable]
      refine tsum_congr fun j => ?_
      rw [lintegral_finsetSum _ fun v _ => hterm j v]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [term, lintegral_indicator, (hcyl j v).1.prod (hcyl j v).1, pow_two]
    _ = C * (1 - q)⁻¹ := by
      simp_rw [fun j v => (hcyl j v).2, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib,
        ← Finset.mul_sum, ← Fintype.sum_pow (fun b => (w b : ℝ≥0∞)⁻¹ * p.toMeasure {b} ^ 2), hcoll]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ∞ := ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))
  filter_upwards [ae_lt_top hk.lintegral_prod_right' hE.ne] with z hz
  have hm : Measurable (π z) := hπ.comp (measurable_const.prodMk measurable_id)
  refine le_dimH_of_finite_energy (μ := ν.map (π z)) ?_ u ?_
  · simp [Measure.map_apply hm (hK z), show π z ⁻¹' K z = univ from eq_univ_of_forall (hmem z)]
  · rw [lintegral_map (Measurable.lintegral_prod_right' (f := fun xy : ℝ × ℝ =>
      edist xy.1 xy.2 ^ (-(u : ℝ))) (by fun_prop)) hm]
    have inner (x : ℝ) : ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂ν.map (π z) =
        ∫⁻ τ, edist x (π z τ) ^ (-(u : ℝ)) ∂ν := lintegral_map (by fun_prop) hm
    simp_rw [inner]
    exact (lintegral_prod (k z) (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ).symm.trans_lt hz

end SmoothDimensionDrop.TranslationEnergy
