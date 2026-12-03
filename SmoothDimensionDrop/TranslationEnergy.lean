module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Translation parameters and block energies

We compare two values of a single translation coordinate with all other coordinates
held fixed. Nonexpanding original branches may reverse orientation.
-/

namespace SmoothDimensionDrop.TranslationEnergy

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- Append a string of reset symbols to the first `n+k` raw labels. Any
continuation starts after the completed block of length `n+2*k+1`. -/
def pad {A : Type*} (reset : A) (n k : ℕ) (x tail : ℕ → A) (i : ℕ) : A :=
  if i < n+k then x i else if i < n+2*k+1 then reset else tail (i-(n+2*k+1))

/-- Uniform variation in the selected translation coordinate. -/
def TailBound (r s t x y : ℝ) : Prop := |y - x| ≤ |t - s| / (1 - r)

/-- The finite-tail estimate is invariant under both kinds of branch. An original
branch does not expand distance, while a new branch has slope `r` and its
translation changes by at most the change in the selected coordinate. -/
theorem tailBound_word {ι : Type*} (g : ι → ℝ → ℝ → ℝ) (I : Set ℝ)
    {r s t : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hmap : ∀ a z, z = s ∨ z = t → MapsTo (g a z) I I)
    (hstep : ∀ a, ∀ x ∈ I, ∀ y ∈ I,
      |g a t y - g a s x| ≤ |y - x| ∨
      |g a t y - g a s x| ≤ r * |y - x| + |t - s|)
    (w : List ι) {x : ℝ} (hx : x ∈ I) :
    TailBound r s t (w.foldr (fun a => g a s) x) (w.foldr (fun a => g a t) x) := by
  have hmem (z : ℝ) (hz : z = s ∨ z = t) (v : List ι) :
      v.foldr (fun a => g a z) x ∈ I := by
    induction v with
    | nil => exact hx
    | cons a v ih => exact hmap a z hz ih
  induction w with
  | nil => simpa [TailBound] using (div_nonneg (abs_nonneg (t - s)) (by linarith : 0 ≤ 1 - r))
  | cons a v ih =>
    rcases hstep a _ (hmem s (Or.inl rfl) v) _ (hmem t (Or.inr rfl) v) with h | h
    · exact h.trans ih
    · refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ih hr) (le_refl |t-s|)).trans ?_)
      apply le_of_eq
      rw [eq_div_iff (by linarith : (1-r) ≠ 0), add_mul, mul_assoc,
        div_mul_cancel₀ _ (by linarith : (1-r) ≠ 0)]
      ring

/-- Pointwise convergence of finite codes suffices for the tail variation estimate. -/
theorem tailBound_limit {r s t x y : ℝ} {X Y : ℕ → ℝ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (h : ∀ n, TailBound r s t (X n) (Y n)) : TailBound r s t x y :=
  le_of_tendsto' (hy.sub hx).abs h

/-- Signed variation at the first differing symbols. The first branch uses the
selected coordinate and the second branch holds its translation fixed. -/
theorem firstDiscrepancy_slope {r s t x₁ x₂ y₁ y₂ a b : ℝ}
    (hr : 0 ≤ r) (hst : s ≤ t)
    (hx : TailBound r s t x₁ x₂) (hy : TailBound r s t y₁ y₂) :
    (1 - 2 * r / (1 - r)) * (t - s) ≤
      ((r*x₂+a+t) - (r*y₂+b)) - ((r*x₁+a+s) - (r*y₁+b)) := by
  unfold TailBound at hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hx hy
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hr
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hr
  convert le_trans (le_of_eq (show (1 - 2*r/(1-r))*(t-s) =
    t-s + r*(-((t-s)/(1-r))) - r*((t-s)/(1-r)) by ring)) (by linarith [hl,hu] :
    t-s + r*(-((t-s)/(1-r))) - r*((t-s)/(1-r)) ≤
      t-s + r*(x₂-x₁) - r*(y₂-y₁)) using 1; ring

theorem firstDiscrepancy_slope_pos {r : ℝ} (hr : r < 1/3) :
    0 < 1 - 2*r/(1-r) := by
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)

/-- An increasing function with a uniform lower slope on a parameter slice has
an inverse Lipschitz bound on that slice. -/
theorem antilipschitz_of_slope {Q : Set ℝ} {f : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ s ∈ Q, ∀ t ∈ Q, s ≤ t → (c : ℝ)*(t-s) ≤ f t-f s) :
    AntilipschitzWith c⁻¹ (fun z : Q => f z) := by
  apply AntilipschitzWith.of_le_mul_dist
  have aux (s t : Q) (hst : s ≤ t) : dist s t ≤ (c⁻¹ : ℝ≥0) * dist (f s) (f t) := by
    have hz := h s s.2 t t.2 hst
    have hr : (0 : ℝ) < c := hc
    have ht : (0 : ℝ) ≤ (t : ℝ)-s := sub_nonneg.mpr hst
    have hf : f s ≤ f t := by linarith [mul_nonneg hr.le ht]
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), abs_of_nonpos (sub_nonpos.mpr hf), NNReal.coe_inv]
    apply (mul_le_mul_iff_of_pos_left hr).mp
    field_simp
    linarith
  intro x y
  rcases le_total x y with hxy | hyx
  · exact aux x y hxy
  · simpa only [dist_comm y x, dist_comm (f y) (f x)] using aux y x hyx

/-- The inverse-power kernel is locally integrable in dimension one for
exponents below one. Its actual value at zero is infinity for positive `u`. -/
theorem sliceKernel_integrable {u R : ℝ} (hu : u < 1) :
    (∫⁻ x : ℝ in Metric.ball 0 R, ‖x‖ₑ ^ (-u)) < ∞ := by
  have hi : IntegrableOn (fun x : ℝ => ‖x‖ ^ (-u)) (Metric.ball 0 R) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := u) (by simp)
    · simpa using hu
    · filter_upwards with x
      simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (-u))]
    · exact (measurable_norm.pow_const (-u)).aestronglyMeasurable
  have hne : ∀ᵐ x : ℝ ∂volume.restrict (Metric.ball 0 R), x ≠ 0 :=
    ae_restrict_of_ae (volume.ae_ne 0)
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.lintegral_lt_top
  filter_upwards [hne] with x hx
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx), Real.norm_eq_abs]

/-- Restoring a common prefix with uniform lower contraction factor `L`
increases the integrated inverse power by at most `L ^ (-u)`. -/
theorem restorePrefix_energy {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {x y x' y' : Θ → ℝ} {L : ℝ≥0} {u : ℝ} (hu : 0 ≤ u)
    (hm : Measurable fun z => edist (x z) (y z) ^ (-u))
    (h : ∀ z, (L : ℝ≥0∞) * edist (x z) (y z) ≤ edist (x' z) (y' z)) :
    (∫⁻ z, edist (x' z) (y' z) ^ (-u) ∂μ) ≤
      (L : ℝ≥0∞) ^ (-u) * ∫⁻ z, edist (x z) (y z) ^ (-u) ∂μ := by
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro z
  change edist (x' z) (y' z) ^ (-u) ≤ (L : ℝ≥0∞) ^ (-u) * edist (x z) (y z) ^ (-u)
  rw [← ENNReal.mul_rpow_of_ne_top (x := (L : ℝ≥0∞)) ENNReal.coe_ne_top (edist_ne_top (x z) (y z)),
    ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (h z) hu)

/-- A cylinder specified by the first `j` block choices. -/
def blockCylinder {B : Type*} {j : ℕ} (w : Fin j → B) : Set (ℕ → B) :=
  {x | ∀ i : Fin j, x i = w i}

theorem measurableSet_blockCylinder {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] {j : ℕ} (w : Fin j → B) :
    MeasurableSet (blockCylinder w) := by
  have heq : blockCylinder w = ⋂ i : Fin j, (fun x : ℕ → B => x i) ⁻¹' {w i} := by
    ext x; simp [blockCylinder]
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

/-- Cylinder masses of the actual independent infinite product of a block law. -/
theorem bernoulli_cylinder_mass {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    (law : Measure B) [IsProbabilityMeasure law] {j : ℕ} (w : Fin j → B) :
    Measure.infinitePi (fun _ : ℕ => law) (blockCylinder w) = ∏ i, law {w i} := by
  let t (i : ℕ) : Set B := if h : i < j then {w ⟨i,h⟩} else univ
  have hset : blockCylinder w = Set.pi (Finset.range j) t := by
    ext x
    constructor
    · intro h i hi
      have hij : i < j := Finset.mem_range.mp hi
      simpa [t, hij] using h ⟨i,hij⟩
    · intro h i
      have h' := h i (Finset.mem_range.mpr i.isLt)
      simpa [t, i.isLt] using h'
  have hmeas (i : ℕ) (hi : i ∈ Finset.range j) : MeasurableSet (t i) := by
    simp [t, Finset.mem_range.mp hi]
  rw [hset, Measure.infinitePi_pi _ hmeas, Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  simp [t, Finset.mem_range.mp hi]

/-- If every block has probability uniformly less than one, the product law
gives zero mass to every individual block sequence. -/
theorem bernoulli_nullSingleton {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    (law : Measure B) [IsProbabilityMeasure law] {q : ℝ≥0∞} (hq : q < 1)
    (hprob : ∀ b, law {b} ≤ q) :
    NullSingletonClass (Measure.infinitePi (fun _ : ℕ => law)) := by
  constructor
  intro x
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  intro j
  have hsub : {x} ⊆ blockCylinder (fun i : Fin j => x i) := by
    rintro _ rfl i
    rfl
  apply (measure_mono hsub).trans
  rw [bernoulli_cylinder_mass]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (s := (Finset.univ : Finset (Fin j))) (fun i _ => hprob (x i))

/-- Integrating any first-discrepancy bound over independent block addresses
costs the squared mass of each common cylinder. -/
theorem pairIntegral_le_prefixSum {B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (ν : Measure (ℕ → B)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (Φ : (ℕ → B) × (ℕ → B) → ℝ≥0∞)
    (A : (j : ℕ) → (Fin j → B) → ℝ≥0∞)
    (hΦ : ∀ (j : ℕ) (x y : ℕ → B), (∀ i : Fin j, x i = y i) → x j ≠ y j →
      Φ (x,y) ≤ A j (fun i => x i)) :
    (∫⁻ p, Φ p ∂ν.prod ν) ≤ ∑' j, ∑ w : Fin j → B, A j w * ν (blockCylinder w) ^ 2 := by
  classical
  let term (j : ℕ) (w : Fin j → B) := ((blockCylinder w) ×ˢ (blockCylinder w)).indicator
      (fun _ => A j w)
  have hterm (j : ℕ) (w : Fin j → B) : Measurable (term j w) :=
    measurable_const.indicator ((measurableSet_blockCylinder w).prod (measurableSet_blockCylinder w))
  have hne : ∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae measurableSet_diagonal.compl).mpr
    exact ae_of_all _ fun x => (ν.ae_ne x).mono fun y hy => Ne.symm hy
  calc
    _ ≤ ∫⁻ p, ∑' j, ∑ w : Fin j → B, term j w p ∂ν.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hne] with p hp
      have hex : ∃ j, p.1 j ≠ p.2 j := by simpa [funext_iff] using hp
      let j := Nat.find hex
      let w : Fin j → B := fun i => p.1 i
      have hpre (i : Fin j) : p.1 i = p.2 i := not_not.mp (Nat.find_min hex i.isLt)
      have hmem : p ∈ blockCylinder w ×ˢ blockCylinder w :=
        ⟨fun _ => rfl, fun i => (hpre i).symm⟩
      have hbound : Φ p ≤ term j w p := by
        rw [show term j w p = A j w from indicator_of_mem hmem _]
        exact hΦ j p.1 p.2 hpre (Nat.find_spec hex)
      exact hbound.trans ((Finset.single_le_sum (f := fun v => term j v p)
        (fun _ _ => zero_le) (Finset.mem_univ w)).trans (ENNReal.le_tsum (f := fun k => ∑ v : Fin k → B, term k v p) j))
    _ = _ := by
      rw [lintegral_tsum (fun j => (Finset.measurable_sum _ (fun w _ => hterm j w)).aemeasurable)]
      apply tsum_congr
      intro j
      rw [lintegral_finsetSum _ (fun w _ => hterm j w)]
      apply Finset.sum_congr rfl
      intro w _
      simp [term, lintegral_indicator,
        (measurableSet_blockCylinder w).prod (measurableSet_blockCylinder w), pow_two]

/-- The prefix sum for a Bernoulli law has an explicit finite geometric factor
when the weighted collision sum of one block is below one. -/
theorem bernoulli_prefixSum {B : Type*} [Fintype B] [MeasurableSpace B]
    (ν : Measure (ℕ → B)) (p a : B → ℝ≥0∞) (C : ℝ≥0∞)
    (hcyl : ∀ (j : ℕ) (w : Fin j → B), ν (blockCylinder w) = ∏ i, p (w i)) :
    (∑' j, ∑ w : Fin j → B, (C * ∏ i, a (w i)) * ν (blockCylinder w)^2) =
      C * (1 - ∑ b, a b * p b ^ 2)⁻¹ := by
  simp_rw [hcyl, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum,
    ← Fintype.sum_pow (fun b => a b * p b ^ 2)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Finite Riesz energy of a measure charging a set forces the Hausdorff
dimension of that set to be at least the exponent. The kernel takes value
infinity on the diagonal when the exponent is positive. -/
theorem le_dimH_of_finite_energy {μ : Measure ℝ} [SFinite μ] {K : Set ℝ}
    (hK : 0 < μ K) (u : ℝ≥0)
    (hE : (∫⁻ x, ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂μ ∂μ) < ∞) :
    (u : ℝ≥0∞) ≤ dimH K := by
  let P (x : ℝ) : ℝ≥0∞ := ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂μ
  have hmeas : Measurable P := by
    exact Measurable.lintegral_prod_right' (f := fun xy : ℝ × ℝ =>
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

/-- Fubini's almost-everywhere conclusion for a measurable family of coding
maps, expressed using the energy of two independent symbolic samples. -/
theorem ae_dimH_of_average_energy {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (μΘ : Measure Θ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (π : Θ → Ω → ℝ) (hπ : Measurable (Function.uncurry π))
    (K : Θ → Set ℝ) (hK : ∀ z, MeasurableSet (K z))
    (hmem : ∀ z ω, π z ω ∈ K z) (u : ℝ≥0)
    (hmean : (∫⁻ z, ∫⁻ ω, ∫⁻ τ, edist (π z ω) (π z τ) ^ (-(u : ℝ)) ∂ν ∂ν ∂μΘ) < ∞) :
    ∀ᵐ z ∂μΘ, (u : ℝ≥0∞) ≤ dimH (K z) := by
  have hkernel : Measurable (fun p : (Θ × Ω) × Ω =>
      edist (π p.1.1 p.1.2) (π p.1.1 p.2) ^ (-(u : ℝ))) := by
    apply Measurable.pow_const
    exact (hπ.comp measurable_fst).edist (hπ.comp (measurable_fst.fst.prodMk measurable_snd))
  have hE := hkernel.lintegral_prod_right' (ν := ν) |>.lintegral_prod_right' (ν := ν)
  filter_upwards [ae_lt_top hE hmean.ne] with z hz
  have hm : Measurable (π z) := hπ.comp (measurable_const.prodMk measurable_id)
  refine le_dimH_of_finite_energy (μ := ν.map (π z)) ?_ u ?_
  · have heq : π z ⁻¹' K z = univ := eq_univ_of_forall (hmem z)
    simp [Measure.map_apply hm (hK z), heq]
  · have hmK : Measurable (fun x : ℝ => ∫⁻ y, edist x y ^ (-(u : ℝ)) ∂ν.map (π z)) :=
      Measurable.lintegral_prod_right' (f := fun xy : ℝ × ℝ =>
        edist xy.1 xy.2 ^ (-(u : ℝ))) (by fun_prop)
    rw [lintegral_map hmK hm]
    have inner (x : ℝ) : (∫⁻ y, edist x y ^ (-(u : ℝ)) ∂ν.map (π z)) =
        ∫⁻ ω, edist x (π z ω) ^ (-(u : ℝ)) ∂ν :=
      lintegral_map (f := fun y => edist x y ^ (-(u : ℝ))) (by fun_prop) hm
    simpa only [inner] using hz

/-- The Bernoulli common-prefix argument for parametrised block codes. The
geometric input is the integrated pair bound after a specified first discrepancy.
The conclusion holds for the physical image of almost every parameter. -/
theorem ae_dimH_of_firstDiscrepancy {Θ B : Type*} [MeasurableSpace Θ] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μΘ : Measure Θ) [SFinite μΘ]
    (law : Measure B) [IsProbabilityMeasure law] {q : ℝ≥0∞} (hq : q < 1)
    (hprob : ∀ b, law {b} ≤ q) (π : Θ → (ℕ → B) → ℝ)
    (hπ : Measurable (Function.uncurry π)) (K : Θ → Set ℝ)
    (hK : ∀ z, MeasurableSet (K z)) (hmem : ∀ z x, π z x ∈ K z) (u : ℝ≥0)
    (a : B → ℝ≥0∞) {C : ℝ≥0∞} (hC : C < ∞) (hcoll : ∑ b, a b * law {b} ^ 2 < 1)
    (hpair : ∀ j (x y : ℕ → B), (∀ i : Fin j, x i = y i) → x j ≠ y j →
      (∫⁻ z, edist (π z x) (π z y) ^ (-(u : ℝ)) ∂μΘ) ≤ C * ∏ i : Fin j, a (x i)) :
    ∀ᵐ z ∂μΘ, (u : ℝ≥0∞) ≤ dimH (K z) := by
  let ν := Measure.infinitePi (fun _ : ℕ => law)
  have : NullSingletonClass ν := bernoulli_nullSingleton law hq hprob
  let k (z : Θ) (p : (ℕ → B) × (ℕ → B)) := edist (π z p.1) (π z p.2) ^ (-(u : ℝ))
  have hk : Measurable (Function.uncurry k) :=
    ((hπ.comp (measurable_fst.prodMk measurable_snd.fst)).edist
      (hπ.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const _
  apply ae_dimH_of_average_energy μΘ ν π hπ K hK hmem u
  calc
    _ = ∫⁻ z, ∫⁻ p, k z p ∂ν.prod ν ∂μΘ := by
      apply lintegral_congr
      intro z
      exact (lintegral_prod _ ((hk.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
    _ = ∫⁻ p, ∫⁻ z, k z p ∂μΘ ∂ν.prod ν := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ _ := pairIntegral_le_prefixSum ν _ (fun j w => C * ∏ i : Fin j, a (w i)) hpair
    _ = C * (1 - ∑ b, a b * law {b} ^ 2)⁻¹ :=
      bernoulli_prefixSum ν (fun b => law {b}) a C (fun _ w => bernoulli_cylinder_mass law w)
    _ < ∞ := ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hcoll))

/-- The canonical block law for positive contraction weights. Here `w b` is
the lower contraction for block `b` raised to the energy exponent. -/
noncomputable def blockLaw {B : Type*} [Fintype B] (w : B → ℝ≥0)
    (hZ : 1 < ∑ b, w b) : PMF B :=
  PMF.ofFintype (fun b => ((w b / ∑ i, w i : ℝ≥0) : ℝ≥0∞)) (by
    norm_cast
    rw [← Finset.sum_div, div_self (ne_of_gt (zero_lt_one.trans hZ))])

theorem blockLaw_collision {B : Type*} [Fintype B] (w : B → ℝ≥0)
    (hw : ∀ b, 0 < w b) (hZ : 1 < ∑ b, w b) :
    ∑ b, (w b : ℝ≥0∞)⁻¹ * blockLaw w hZ b ^ 2 = ((∑ b, w b : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have heach (b : B) : (w b)⁻¹ * (w b / ∑ b, w b)^2 = w b / (∑ b, w b)^2 := by
    field_simp [(hw b).ne', (zero_lt_one.trans hZ).ne']
  have hreal : ∑ b, (w b)⁻¹ * (w b / ∑ b, w b)^2 = (∑ b, w b)⁻¹ := by
    simp_rw [heach]
    rw [← Finset.sum_div]
    field_simp [(zero_lt_one.trans hZ).ne']
  calc
    _ = ∑ b, (((w b)⁻¹ * (w b / ∑ i, w i)^2 : ℝ≥0) : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [blockLaw, PMF.ofFintype_apply, ENNReal.coe_mul,
        ENNReal.coe_inv (hw b).ne', ENNReal.coe_pow]
    _ = _ := by rw [← ENNReal.ofNNReal_finsetSum, hreal, ENNReal.coe_inv (zero_lt_one.trans hZ).ne']

/-- The block-weight form used in the manuscript: the only energy inputs are
`∑ w > 1` and the geometric estimates for individual pairs of block sequences. -/
theorem ae_dimH_of_blockWeights {Θ B : Type*} [MeasurableSpace Θ] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μΘ : Measure Θ) [SFinite μΘ]
    (w : B → ℝ≥0) (hw : ∀ b, 0 < w b) (hw' : ∀ b, w b ≤ 1) (hZ : 1 < ∑ b, w b)
    (π : Θ → (ℕ → B) → ℝ) (hπ : Measurable (Function.uncurry π))
    (K : Θ → Set ℝ) (hK : ∀ z, MeasurableSet (K z)) (hmem : ∀ z x, π z x ∈ K z)
    (u : ℝ≥0) {C : ℝ≥0∞} (hC : C < ∞)
    (hpair : ∀ j (x y : ℕ → B), (∀ i : Fin j, x i = y i) → x j ≠ y j →
      (∫⁻ z, edist (π z x) (π z y) ^ (-(u : ℝ)) ∂μΘ) ≤ C * ∏ i : Fin j, (w (x i) : ℝ≥0∞)⁻¹) :
    ∀ᵐ z ∂μΘ, (u : ℝ≥0∞) ≤ dimH (K z) := by
  let p := blockLaw w hZ
  let q : ℝ≥0∞ := ((∑ b, w b : ℝ≥0) : ℝ≥0∞)⁻¹
  have hZ0 : (∑ b, w b) ≠ 0 := (zero_lt_one.trans hZ).ne'
  have hq : q < 1 := by
    change ((∑ b, w b : ℝ≥0) : ℝ≥0∞)⁻¹ < 1
    rw [← ENNReal.coe_inv hZ0, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact inv_lt_one_of_one_lt₀ hZ
  have hp (b : B) : p.toMeasure {b} ≤ q := by
    rw [p.toMeasure_apply_singleton b (measurableSet_singleton _)]
    change ((w b / ∑ i, w i : ℝ≥0) : ℝ≥0∞) ≤ ((∑ i, w i : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv hZ0]
    apply ENNReal.coe_le_coe.mpr
    calc
      w b / (∑ i, w i) = w b * (∑ i, w i)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 1 * (∑ i, w i)⁻¹ := by gcongr; exact hw' b
      _ = _ := one_mul _
  have hcoll : ∑ b, (w b : ℝ≥0∞)⁻¹ * p.toMeasure {b} ^ 2 < 1 := by
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      p, blockLaw_collision w hw hZ] using hq
  exact ae_dimH_of_firstDiscrepancy μΘ p.toMeasure hq hp π hπ K hK hmem u
    (fun b => (w b : ℝ≥0∞)⁻¹) hC hcoll hpair

end SmoothDimensionDrop.TranslationEnergy
