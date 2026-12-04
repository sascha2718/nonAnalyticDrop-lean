module

public import SmoothDimensionDrop.RecordedPressure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Nonatomicity of the uniform stationary law

All statements work on the compact physical attractor as the state space, so that injection and
contraction are required only there. The contradiction uses the common finite set of atoms of
greatest mass.
-/

namespace SmoothDimensionDrop.RecordedDynamics

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X A : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype A] [Nonempty A]

/-- Prefix one full label to an address. -/
def prepend {A : Type*} (a : A) (ω : ℕ → A) : ℕ → A
  | 0 => a
  | i + 1 => ω i

/-- Prepending an independent label with law `m` leaves the Bernoulli product law
unchanged. This version is stated for arbitrary coordinate law. -/
theorem prepend_preserves {A : Type*} [MeasurableSpace A] (m : Measure A)
    [IsProbabilityMeasure m] :
    MeasurePreserving (fun p : A × (ℕ → A) => prepend p.1 p.2)
      (m.prod (Measure.infinitePi (fun _ : ℕ => m))) (Measure.infinitePi (fun _ : ℕ => m)) := by
  have hcons : Measurable (fun p : A × (ℕ → A) => prepend p.1 p.2) :=
    measurable_pi_iff.2 fun
      | 0 => measurable_fst
      | i+1 => (measurable_pi_apply i).comp measurable_snd
  refine ⟨hcons,Measure.eq_infinitePi _ fun S t ht => ?_⟩
  let T := S.preimage Nat.succ Nat.succ_injective.injOn
  let H := if 0 ∈ S then t 0 else univ
  have e : (fun p : A × (ℕ → A) => prepend p.1 p.2) ⁻¹' ((S : Set ℕ).pi t) =
      H ×ˢ ((T : Set ℕ).pi (fun i => t (i+1))) := by
    ext ⟨a,ω⟩
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,H]
    constructor
    · intro h
      exact ⟨by split_ifs with hz; exacts [h 0 hz, trivial],
        fun i hi => h (i+1) (by simpa [T] using hi)⟩
    · rintro ⟨hp,hq⟩ (_|i) hi
      · simpa [hi,prepend] using hp
      · exact hq i (by simpa [T] using hi)
  rw [Measure.map_apply hcons (MeasurableSet.pi S.countable_toSet (fun i _ => ht i)),e,
    Measure.prod_prod,Measure.infinitePi_pi _ fun i _ => ht _,
    show ∏ i ∈ T, m (t (i+1)) = ∏ i ∈ S.erase 0, m (t i) by
      rw [← show T.map ⟨Nat.succ,Nat.succ_injective⟩ = S.erase 0 by ext i; cases i <;> simp [T],
        Finset.prod_map]; rfl]
  by_cases hz : 0 ∈ S
  · simpa [H,hz] using Finset.mul_prod_erase S (fun i => m (t i)) hz
  · simp [H,hz]

/-- The result after applying the first `n` outer letters to a fixed base point. -/
def truncation (g : A → X → X) (z : X) : ℕ → (ℕ → A) → X
  | 0, _ => z
  | n+1, ω => g (ω 0) (truncation g z n (fun j => ω (j+1)))

omit [MeasurableSingletonClass X] in
/-- For instance, take the state space to be the physical attractor as a metric subtype.
Uniformly choosing a finite subalphabet gives a stationary, atomless probability, the image of
the uniform Bernoulli law under the coding map. The atoms of greatest mass of a stationary law
form a finite set covered by each branch, so it has diameter zero and is a common fixed point. -/
theorem exists_stationary_no_atoms [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (g : A → X → X) (b : ℝ≥0) (hb : (b:ℝ)<1) (hg : ∀ i, LipschitzWith b (g i))
    (hi : ∀ i, Function.Injective (g i)) (hfixed : ¬∃ x, ∀ i, g i x = x) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ x : X, μ {x} = 0) ∧
      μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i) := by
  have hgm (i : A) : Measurable (g i) := (hg i).continuous.measurable
  obtain ⟨π,hπ,hcons⟩ :
      ∃ π : (ℕ → A) → X, Measurable π ∧ ∀ i ω, π (prepend i ω) = g i (π ω) := by
    let z := Classical.arbitrary X
    let C := Metric.diam (univ : Set X)
    have hmeas (n : ℕ) : Measurable (truncation g z n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        have hfamily : Measurable (fun p : A × X => g p.1 p.2) :=
          measurable_from_prod_countable_right hgm
        have htail : Measurable (fun (ω : ℕ → A) (i:ℕ) => ω (i+1)) :=
          Measurable.of_eval fun i => measurable_pi_apply (i+1)
        change Measurable (fun ω : ℕ → A => g (ω 0) (truncation g z n (fun j => ω (j+1))))
        exact hfamily.comp ((measurable_pi_apply 0).prodMk (ih.comp htail))
    have hdist (n : ℕ) (ω : ℕ → A) :
        dist (truncation g z n ω) (truncation g z (n+1) ω) ≤ C * (b:ℝ)^n := by
      induction n generalizing ω with
      | zero =>
        simpa [C,truncation] using (Metric.dist_le_diam_of_mem
          (s := (univ : Set X)) isCompact_univ.isBounded (mem_univ z) (mem_univ (g (ω 0) z)))
      | succ n ih =>
        exact ((hg (ω 0)).dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left
          (ih (fun j => ω (j+1))) b.coe_nonneg).trans_eq (by ring))
    let π (ω : ℕ → A) := limUnder atTop fun n => truncation g z n ω
    have hlim (ω : ℕ → A) : Tendsto (fun n => truncation g z n ω) atTop (𝓝 (π ω)) :=
      (cauchySeq_of_le_geometric (b:ℝ) C hb fun n => hdist n ω).tendsto_limUnder
    refine ⟨π,measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim),fun i ω => ?_⟩
    exact tendsto_nhds_unique ((hlim (prepend i ω)).comp (tendsto_add_atTop_nat 1))
      (((hg i).continuous.tendsto _).comp (hlim ω))
  let m : Measure A := ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.dirac i
  have : IsProbabilityMeasure m := ⟨by simp [m,ENNReal.mul_inv_cancel]⟩
  have hpre := prepend_preserves m
  obtain ⟨μ,hprob,hs⟩ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i) := by
    refine ⟨(Measure.infinitePi fun _ => m).map π,inferInstance,Measure.ext fun s hs => ?_⟩
    conv_lhs => rw [Measure.map_apply hπ hs, ← hpre.map_eq,
      Measure.map_apply hpre.measurable (hπ hs), Measure.prod_apply (hpre.measurable (hπ hs))]
    simp [m,lintegral_finsetSum_measure,Measure.map_apply (hgm _) hs,
      Measure.map_apply hπ ((hgm _) hs)]
    simp [Set.preimage,hcons]
  refine ⟨μ,hprob,fun x => ?_,hs⟩
  by_contra hx
  have hH : {y | μ.real {x} ≤ μ.real {y}}.Finite := by
    by_contra hinf
    exact measure_ne_top μ _ (Set.Infinite.meas_eq_top hinf ⟨μ {x},hx,fun y hy =>
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hy⟩)
  obtain ⟨z,hz,hm⟩ := Set.exists_max_image _ (fun y => μ.real {y}) hH
    ⟨x,(le_rfl : μ.real {x} ≤ _)⟩
  have hzpos : 0 < μ.real {z} := (ENNReal.toReal_pos hx (measure_ne_top μ _)).trans_le hz
  have hsing (i : A) (v : X) : g i ⁻¹' {g i v} = {v} := by ext w; exact (hi i).eq_iff
  have hle (j : A) (y : X) : μ.real (g j ⁻¹' {y}) ≤ μ.real {z} := by
    by_cases hp : y ∈ range (g j)
    · obtain ⟨v,rfl⟩ := hp
      simpa [hsing] using (le_total (μ.real {x}) (μ.real {v})).elim (hm v) (fun h => h.trans hz)
    · simp [Set.preimage_singleton_eq_empty.2 hp, hzpos.le]
  let S := {y | μ.real {y} = μ.real {z}}
  have hS : S.Finite := hH.subset fun y hy => hz.trans_eq hy.symm
  have hbal (y : X) : (Fintype.card A : ℝ) * μ.real {y} = ∑ i, μ.real (g i ⁻¹' {y}) := by
    conv_lhs => rw [hs]
    simp [measureReal_def, Measure.map_apply (hgm _) (measurableSet_singleton y),
      ENNReal.toReal_sum, ENNReal.mul_ne_top, Finset.mul_sum]
  have hkey (i : A) (y : X) (hy : y ∈ S) : y ∈ g i '' S := by
    have he := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j y).1
      (by simp [← hbal y, hy.out]) i (Finset.mem_univ _)
    by_cases hp : y ∈ range (g i)
    · obtain ⟨v,rfl⟩ := hp
      exact ⟨v,(by simpa [hsing] using he : μ.real {v} = _),rfl⟩
    · simp [Set.preimage_singleton_eq_empty.2 hp] at he
      linarith
  have hd : Metric.diam S ≤ b * Metric.diam S :=
    (Metric.diam_mono (hkey (Classical.arbitrary A)) (hS.image _).isBounded).trans
      ((hg _).diam_image_le S hS.isBounded)
  have hd0 : Metric.diam S ≤ 0 := by nlinarith [Metric.diam_nonneg (s := S)]
  refine hfixed ⟨z,fun i => ?_⟩
  obtain ⟨v,hv,hgv⟩ := hkey i z rfl
  rwa [dist_le_zero.mp ((Metric.dist_le_diam_of_mem hS.isBounded hv rfl).trans hd0)] at hgv

open Classical in
/-- The number of visits to `U` before the letters are applied, innermost first. -/
noncomputable def pathVisits (g : A → X → X) (U : Set X) : X → List A → ℕ
  | _, [] => 0
  | x, i :: w => (if x ∈ U then 1 else 0) + pathVisits g U (g i x) w

/-- The total over the entire finite uniform word space. -/
noncomputable def totalVisits (g : A → X → X) (U : Set X) (n : ℕ) (x : X) : ℕ :=
  ∑ w : Fin n → A, pathVisits g U x (List.ofFn w)

omit [MeasurableSingletonClass X] [Nonempty A] [MeasurableSpace X] in
theorem totalVisits_succ (g : A → X → X) (U : Set X) (n : ℕ) (x : X) [Decidable (x ∈ U)] :
    totalVisits g U (n+1) x = Fintype.card A ^ (n+1) * (if x ∈ U then 1 else 0) +
      ∑ i, totalVisits g U n (g i x) := by
  unfold totalVisits
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp,Fintype.sum_prod_type]
  change (∑ i:A, ∑ w:Fin n → A, pathVisits g U x (List.ofFn (Fin.cons i w))) = _
  simp only [List.ofFn_cons,pathVisits,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring_nf

omit [Nonempty A] [MeasurableSingletonClass X] in
theorem measurable_totalVisits (g : A → X → X) (hg : ∀ i, Measurable (g i))
    (U : Set X) (hU : MeasurableSet U) (n : ℕ) : Measurable (totalVisits g U n) := by
  classical
  induction n with
  | zero =>
    unfold totalVisits
    simp [pathVisits]
  | succ n ih =>
    rw [funext (fun x => totalVisits_succ g U n x)]
    exact (measurable_const.mul (measurable_const.ite hU measurable_const)).add
      (Finset.measurable_fun_sum _ fun i _ => ih.comp (hg i))

open RecordedPressure

omit [MeasurableSingletonClass X] in
/-- Finite-word counting for an actual stationary orbit and all of its possible
records. No estimate on the number of lifted words is an assumption. Averaged over the
stationary law, the full-word count of visits to `U` is `n` times the mass of `U` times the
number of words, so some starting point does no worse. -/
theorem uniform_recording_bound {B : Type*} [DecidableEq B]
    (g : A → X → X) (hg : ∀ i, Measurable (g i))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i))
    (U : Set X) (hU : MeasurableSet U) (label : X → A → B) (step : X → B → X)
    (amb : X → B → Bool) (M n : ℕ) (hM : 1 ≤ M)
    (hstep : ∀ x i, step x (label x i) = g i x) (hamb : ∀ x b, amb x b → x ∈ U)
    (hlabel : ∀ x b, (Finset.univ.filter fun a => label x a = b).card ≤
      if amb x b then M else 1)
    (Y : Finset (List B)) (weight : List B → ℝ) (v : ℝ) (hv : 0 ≤ v)
    (hY : ∀ x (w : Fin n → A), record label step x (List.ofFn w) ∈ Y)
    (hweight : ∀ y ∈ Y, 0 ≤ weight y)
    (hlo : ∀ x (w : Fin n → A), v ≤ weight (record label step x (List.ofFn w))) :
    (Fintype.card A : ℝ)^n * v ≤
      2 * (M:ℝ)^(2 * ((n:ℝ)*μ.real U)) * ∑ y ∈ Y, weight y := by
  classical
  have hmean (k : ℕ) : ∫⁻ x, (totalVisits g U k x : ℝ≥0∞) ∂μ =
      (Fintype.card A : ℝ≥0∞)^k * k * μ U := by
    induction k with
    | zero => simp [totalVisits,pathVisits]
    | succ k ih =>
      have hfun : (fun x => (totalVisits g U (k+1) x : ℝ≥0∞)) =
          fun x => (Fintype.card A : ℝ≥0∞)^(k+1) * U.indicator 1 x +
            ∑ i, (totalVisits g U k (g i x) : ℝ≥0∞) := by
        funext x
        rw [totalVisits_succ]
        by_cases h : x ∈ U <;> simp [h]
      have hm : Measurable fun x => (totalVisits g U k x : ℝ≥0∞) :=
        measurable_from_nat.comp (measurable_totalVisits g hg U hU k)
      have hbranch : ∑ i, ∫⁻ x, (totalVisits g U k (g i x) : ℝ≥0∞) ∂μ =
          (Fintype.card A : ℝ≥0∞) * ∫⁻ x, (totalVisits g U k x : ℝ≥0∞) ∂μ := by
        conv_rhs => arg 2; rw [hs]
        simp only [lintegral_finsetSum_measure,lintegral_smul_measure,lintegral_map hm (hg _),
          smul_eq_mul,← Finset.mul_sum,← mul_assoc,one_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by simp)]
      rw [hfun,lintegral_add_left (Measurable.const_mul (measurable_one.indicator hU) _),
        lintegral_const_mul _ (measurable_one.indicator hU),lintegral_indicator_one hU,
        lintegral_finsetSum _ (f := fun i x => (totalVisits g U k (g i x):ℝ≥0∞))
          (fun i _ => hm.comp (hg i)),hbranch,ih]
      push_cast
      ring
  have hvisit (z : X) (w : List A) :
      visits amb step z (record label step z w) ≤ pathVisits g U z w := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih =>
      simp only [record,visits,pathVisits,hstep]
      apply Nat.add_le_add _ (ih _)
      cases e : amb z (label z i) with
      | false => simp
      | true => simp [hamb z _ e]
  obtain ⟨x,hx⟩ := exists_le_lintegral (μ := μ) (f := fun x => (totalVisits g U n x : ℝ≥0∞))
    (measurable_from_nat.comp (measurable_totalVisits g hg U hU n)).aemeasurable
  rw [hmean n] at hx
  let f (u : Fin n → A) := record label step x (List.ofFn u)
  let good := Finset.univ.filter fun u : Fin n → A =>
    (pathVisits g U x (List.ofFn u) : ℝ) ≤ 2 * ((n:ℝ)*μ.real U)
  have hnum : (Fintype.card A : ℝ)^n ≤ 2*(good.card:ℝ) := by
    simpa using half_card_of_mean_le Finset.univ (fun u => (pathVisits g U x (List.ofFn u) : ℝ))
      _ (fun _ _ => Nat.cast_nonneg _)
      (by simpa [totalVisits,mul_assoc,measureReal_def,ENNReal.toReal_sum] using
        ENNReal.toReal_mono (by finiteness) hx)
  have hfib (y) (_ : y ∈ Y) :
      ((good.filter fun u => f u = y).card : ℝ) ≤ (M:ℝ)^(2 * ((n:ℝ)*μ.real U)) := by
    rcases (good.filter fun u => f u = y).eq_empty_or_nonempty with hem | ⟨a,ha⟩
    · simp [hem,Real.rpow_nonneg (Nat.cast_nonneg _) _]
    obtain ⟨hag,rfl⟩ := Finset.mem_filter.mp ha
    have hle : (good.filter fun u => f u = f a).card ≤ M ^ visits amb step x (f a) :=
      (Finset.card_le_card_of_injOn List.ofFn (fun u hu =>
        (Finset.mem_filter.mp hu).2 ▸ mem_lifts_record label step x _)
        List.ofFn_injective.injOn).trans (card_lifts_le label step amb M hlabel x (f a))
    calc
      _ ≤ (M:ℝ) ^ (visits amb step x (f a) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hle
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM)
        ((Nat.cast_le (α := ℝ)).2 (hvisit x _) |>.trans (Finset.mem_filter.mp hag).2)
  have hsum := sum_recorded_le_of_fibres good Y f weight _ (fun u _ => hY x u) hweight hfib
  have hlow : (good.card : ℝ) * v ≤ ∑ u ∈ good, weight (f u) := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ good) => hlo x u
  nlinarith [mul_le_mul_of_nonneg_right hnum hv]

omit [MeasurableSingletonClass X] in
/-- Applying the finite cutoffs leaves a decreasing region whose mass tends to
zero, since its intersection lies in the finite set of short-word fixed points. -/
theorem remaining_mass_tendsto_zero {ι : Type*} [MetricSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, μ {x} = 0)
    (s : Finset ι) (g : ι → X → X)
    (hg : ∀ i ∈ s, ∃ b : ℝ≥0, (b:ℝ)<1 ∧ LipschitzWith b (g i))
    (O : Set X) (hO : MeasurableSet O) (W : ℕ → Set X) (hW : ∀ n, MeasurableSet (W n))
    (hcover : {x ∈ O | ∀ i ∈ s, g i x ≠ x} ⊆ ⋃ n, W n) :
    Tendsto (fun n : ℕ => μ.real (O \ ⋃ i < n, W i)) atTop (𝓝 0) := by
  have : NullSingletonClass μ := ⟨hμ⟩
  have hfix : {x | ∃ i ∈ s, g i x = x}.Finite := by
    refine (s.finite_toSet.biUnion fun i hi => ?_).subset fun x ⟨i,hi,hx⟩ => Set.mem_biUnion hi hx
    obtain ⟨b,hb,hL⟩ := hg i hi
    exact Set.Subsingleton.finite fun x hx y hy =>
      ContractingWith.fixedPoint_unique' (f := g i) ⟨by exact_mod_cast hb,hL⟩ hx hy
  have hrest : (⋂ n, O \ ⋃ i < n, W i) ⊆ {x | ∃ i ∈ s, g i x = x} := fun x hx => by
    by_contra! h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨(Set.mem_iInter.mp hx 0).1,by simpa using h⟩)
    exact (Set.mem_iInter.mp hx (i+1)).2 (Set.mem_biUnion i.lt_succ_self hi)
  have hl := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => O \ ⋃ i < n, W i)
    (fun n => (hO.diff (.iUnion fun i => .iUnion fun _ => hW i)).nullMeasurableSet)
    (fun m n hmn => Set.sdiff_subset_sdiff_right
      (Set.iUnion₂_mono' fun i hi => ⟨i,lt_of_lt_of_le hi hmn,subset_rfl⟩))
    ⟨0,measure_ne_top μ _⟩
  rw [measure_mono_null hrest (hfix.measure_zero μ)] at hl
  simpa [Function.comp_def,measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

end SmoothDimensionDrop.RecordedDynamics
