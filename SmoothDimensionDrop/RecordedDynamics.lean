module

public import SmoothDimensionDrop.RecordedPressure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Finiteness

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

omit [Fintype A] [Nonempty A] in
/-- Only finitely many individual points can have mass at least a fixed positive threshold. -/
theorem finite_heavy_points (μ : Measure X) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) :
    {x : X | a ≤ μ.real {x}}.Finite := by
  classical
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (μ.real univ / a)
  obtain ⟨t,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hsum : (t.card:ℝ) * a ≤ μ.real (t : Set X) := by
    rw [← sum_measureReal_singleton]
    simpa using Finset.sum_le_sum (s := t) (f := fun _ => a) (g := fun x => μ.real {x})
      (fun x hx => hsub hx)
  rw [hcard] at hsum
  exact (not_lt_of_ge (hsum.trans (measureReal_mono (subset_univ _))))
    ((div_lt_iff₀ ha).mp hn)

omit [Nonempty A] in
/-- No uniform stationary law of injective branches has atoms unless the branches
permute a common finite nonempty set. Stationarity here is evaluated at singletons. -/
theorem finite_invariant_of_atom (g : A → X → X) (μ : Measure X) [IsFiniteMeasure μ]
    (hinj : ∀ i, Function.Injective (g i))
    (hstat : ∀ y, (Fintype.card A : ℝ) * μ.real {y} = ∑ i, μ.real (g i ⁻¹' {y}))
    {x : X} (hx : 0 < μ.real {x}) :
    ∃ S : Finset X, S.Nonempty ∧ ∀ i, S.map ⟨g i,hinj i⟩ = S := by
  classical
  let H := (finite_heavy_points μ hx).toFinset
  have hxH : x ∈ H := by simp [H]
  obtain ⟨z,hz,hm⟩ := H.exists_max_image (fun y => μ.real {y}) ⟨x,hxH⟩
  have hzpos : 0 < μ.real {z} := hx.trans_le (hm x hxH)
  have hmax (y : X) : μ.real {y} ≤ μ.real {z} := by
    by_cases hy : y ∈ H
    · exact hm y hy
    · have hlt : μ.real {y} < μ.real {x} := by simpa [H] using hy
      exact hlt.le.trans (hm x hxH)
  let S := H.filter fun y => μ.real {y} = μ.real {z}
  have hpre (i : A) (v : X) : g i ⁻¹' {g i v} = {v} := by
    ext w
    exact (hinj i).eq_iff
  have hmem (y : X) : y ∈ S ↔ μ.real {y} = μ.real {z} := by
    simp only [S,Finset.mem_filter,and_iff_right_iff_imp]
    intro he
    simp [H, he, hm x hxH]
  refine ⟨S,⟨z,(hmem z).2 rfl⟩,fun i => ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro y hy
  have hyz := (hmem y).1 hy
  have hle (j : A) : μ.real (g j ⁻¹' {y}) ≤ μ.real {z} := by
    by_cases hp : ∃ v, g j v = y
    · obtain ⟨v,rfl⟩ := hp
      simpa [hpre] using hmax v
    · have hem : g j ⁻¹' {y} = ∅ := by ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; exact fun h => hp ⟨v,h⟩
      simp [hem,hzpos.le]
  have he : μ.real (g i ⁻¹' {y}) = μ.real {z} := by
    by_contra hne
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => μ.real (g j ⁻¹' {y}))
      (g := fun _ => μ.real {z}) (fun j _ => hle j)
      ⟨i,Finset.mem_univ i,lt_of_le_of_ne (hle i) hne⟩
    simp [← hstat y,hyz] at hlt
  have hp : ∃ v, g i v = y := by
    by_contra! hh
    have hem : g i ⁻¹' {y} = ∅ := by ext v; simpa using hh v
    rw [hem] at he
    simp at he
    linarith
  obtain ⟨v,rfl⟩ := hp
  have hsv : v ∈ S := (hmem v).2 (by simpa [hpre] using he)
  exact Finset.mem_map.mpr ⟨v,hsv,rfl⟩

/-- The stationarity identity implies the maximum-atom relation used above. -/
theorem uniform_singleton_balance (g : A → X → X) (μ : Measure X) [IsFiniteMeasure μ]
    (hg : ∀ i, Measurable (g i))
    (hs : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i)) (x : X) :
    (Fintype.card A : ℝ) * μ.real {x} = ∑ i, μ.real (g i ⁻¹' {x}) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he := congrArg (fun m : Measure X => (m {x}).toReal) hs
  simp only [Measure.finsetSum_apply,Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (hg _) (measurableSet_singleton x)] at he
  have hc : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc) (measure_ne_top μ _))] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← measureReal_def, ← Finset.mul_sum] at he
  rw [he,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- On a metric attractor, contraction forces a finite invariant set to have
diameter zero. Consequently a common atom gives a common fixed point. -/
theorem nonatomic_uniform [MetricSpace X] (g : A → X → X) (μ : Measure X)
    [IsFiniteMeasure μ] (hinj : ∀ i, Function.Injective (g i)) (hg : ∀ i, Measurable (g i))
    (b : ℝ≥0) (hb : (b:ℝ) < 1) (hLip : ∀ i, LipschitzWith b (g i))
    (hfixed : ¬∃ x, ∀ i, g i x = x)
    (hstat : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i)) :
    ∀ x : X, μ {x} = 0 := by
  classical
  intro x
  by_contra hx
  have hpos : 0 < μ.real {x} := ENNReal.toReal_pos hx (measure_ne_top μ _)
  obtain ⟨S,⟨z,hz⟩,hperm⟩ := finite_invariant_of_atom g μ hinj
    (uniform_singleton_balance g μ hg hstat) hpos
  have hset (i : A) : g i '' (S : Set X) = S := by
    simpa using congrArg (fun s : Finset X => (s : Set X)) (hperm i)
  have hd := (hLip (Classical.arbitrary A)).diam_image_le (S : Set X) S.finite_toSet.isBounded
  rw [hset] at hd
  have hdz : Metric.diam (S : Set X) ≤ 0 := by
    by_contra! h
    nlinarith [mul_pos h (sub_pos.mpr hb)]
  apply hfixed
  refine ⟨z,fun i => ?_⟩
  apply dist_le_zero.mp
  apply le_trans _ hdz
  apply Metric.dist_le_diam_of_mem S.finite_toSet.isBounded _ hz
  rw [← hset i]
  exact ⟨z,hz,rfl⟩

/-- Prefix one full label to an address. -/
def prepend {A : Type*} (a : A) (ω : ℕ → A) : ℕ → A
  | 0 => a
  | i + 1 => ω i

/-- Prepending an independent label with law `m` leaves the Bernoulli product law
unchanged. This version is stated for arbitrary coordinate law. -/
theorem prepend_preserves {A : Type*} [MeasurableSpace A] (m : Measure A)
    [IsProbabilityMeasure m] :
    MeasurePreserving (fun (p : A × (ℕ → A)) (i : ℕ) => prepend p.1 p.2 i)
      (m.prod (Measure.infinitePi (fun _ : ℕ => m))) (Measure.infinitePi (fun _ : ℕ => m)) := by
  classical
  have hcons : Measurable (fun (p : A × (ℕ → A)) (i : ℕ) => prepend p.1 p.2 i) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hcons,Measure.eq_infinitePi _ ?_⟩
  intro S t ht
  let T := S.preimage Nat.succ Nat.succ_injective.injOn
  let H := if 0 ∈ S then t 0 else univ
  have e : (fun (p : A × (ℕ → A)) (i : ℕ) => prepend p.1 p.2 i) ⁻¹' ((S : Set ℕ).pi t) =
      H ×ˢ ((T : Set ℕ).pi (fun i => t (i+1))) := by
    ext p
    change (∀ i ∈ S, prepend p.1 p.2 i ∈ t i) ↔
      p.1 ∈ H ∧ ∀ i ∈ T, p.2 i ∈ t (i+1)
    constructor
    · intro h
      constructor
      · by_cases hz : 0 ∈ S
        · simpa [H,hz,prepend] using h 0 hz
        · simp [H,hz]
      · intro i hi
        exact h (Nat.succ i) (Finset.mem_preimage.mp hi)
    · rintro ⟨hp,hq⟩ (_|i) hi
      · simpa [H,hi,prepend] using hp
      · exact hq i (Finset.mem_preimage.mpr hi)
  rw [Measure.map_apply hcons (MeasurableSet.pi S.countable_toSet (fun i _ => ht i)),e,
    Measure.prod_prod,Measure.infinitePi_pi _ fun i _ => ht _]
  have he : T.map ⟨Nat.succ,Nat.succ_injective⟩ = S.erase 0 := by
    ext i
    cases i <;> simp [T]
  have eprod : ∏ i ∈ T, m (t (i+1)) = ∏ i ∈ S.erase 0, m (t i) := by
    rw [← he, Finset.prod_map]; rfl
  rw [eprod]
  by_cases hz : 0 ∈ S
  · simpa [H,hz] using Finset.mul_prod_erase S (fun i => m (t i)) hz
  · simp [H,hz]

omit [MeasurableSingletonClass X] in
/-- The projection of the uniform Bernoulli law under a coding map is stationary. -/
theorem exists_uniform_stationary_of_coding [MeasurableSpace A] [MeasurableSingletonClass A]
    (g : A → X → X) (hg : ∀ i, Measurable (g i)) (π : (ℕ → A) → X) (hπ : Measurable π)
    (hcons : ∀ i ω, π (prepend i ω) = g i (π ω)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i) := by
  classical
  let c := (Fintype.card A : ℝ≥0∞)⁻¹
  let m : Measure A := ∑ i, c • Measure.dirac i
  have hcard : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : IsProbabilityMeasure m := ⟨by
    simp [m,c,Measure.finsetSum_apply,nsmul_eq_mul,ENNReal.mul_inv_cancel hcard]⟩
  let P := Measure.infinitePi (fun _ : ℕ => m)
  refine ⟨P.map π,inferInstance,?_⟩
  apply Measure.ext
  intro s hs
  let cons := fun (p : A × (ℕ → A)) (i : ℕ) => prepend p.1 p.2 i
  have hpre := prepend_preserves m
  have hπs := hπ hs
  calc
    (P.map π) s = P (π ⁻¹' s) := Measure.map_apply hπ hs
    _ = (m.prod P) (cons ⁻¹' (π ⁻¹' s)) := by
      rw [← Measure.map_apply hpre.measurable hπs, hpre.map_eq]
    _ = ∫⁻ a, P (π ⁻¹' (g a ⁻¹' s)) ∂m := by
      rw [Measure.prod_apply (hpre.measurable hπs)]
      congr 1
      funext a
      congr 1
      ext ω
      change π (prepend a ω) ∈ s ↔ g a (π ω) ∈ s
      rw [hcons]
    _ = ∑ i, c * P (π ⁻¹' (g i ⁻¹' s)) := by
      simp [m,lintegral_finsetSum_measure,lintegral_smul_measure]
    _ = _ := by
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
        Measure.map_apply (hg _) hs,Measure.map_apply hπ ((hg _) hs)]
      rfl

/-- The result after applying the first `n` outer letters to a fixed base point. -/
def truncation (g : A → X → X) (z : X) : ℕ → (ℕ → A) → X
  | 0, _ => z
  | n+1, ω => g (ω 0) (truncation g z n (fun j => ω (j+1)))

omit [MeasurableSingletonClass X] [Nonempty A] in
/-- The measurable coding of a compact family of contractions, with its recursion. -/
theorem exists_coding [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (g : A → X → X) (b : ℝ≥0) (hb : (b:ℝ)<1) (hg : ∀ i, LipschitzWith b (g i)) :
    ∃ π : (ℕ → A) → X, Measurable π ∧ ∀ i ω, π (prepend i ω) = g i (π ω) := by
  classical
  let z := Classical.arbitrary X
  let C := Metric.diam (univ : Set X)
  have hmeas (n : ℕ) : Measurable (truncation g z n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hfamily : Measurable (fun p : A × X => g p.1 p.2) :=
        measurable_from_prod_countable_right fun i => (hg i).continuous.measurable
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
  refine ⟨π,measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim),?_⟩
  intro i ω
  exact tendsto_nhds_unique ((hlim (prepend i ω)).comp (tendsto_add_atTop_nat 1))
    (((hg i).continuous.tendsto _).comp (hlim ω))

/-- For instance, take the state space to be the physical attractor as a metric subtype.
Uniformly choosing a finite subalphabet gives a stationary, atomless probability. -/
theorem exists_stationary_no_atoms [MeasurableSpace A] [MeasurableSingletonClass A]
    [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (g : A → X → X) (b : ℝ≥0) (hb : (b:ℝ)<1) (hg : ∀ i, LipschitzWith b (g i))
    (hi : ∀ i, Function.Injective (g i)) (hfixed : ¬∃ x, ∀ i, g i x = x) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ x : X, μ {x} = 0) ∧
      μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i) := by
  obtain ⟨π,hπ,hc⟩ := exists_coding g b hb hg
  obtain ⟨μ,hprob,hs⟩ := exists_uniform_stationary_of_coding g
    (fun i => (hg i).continuous.measurable) π hπ hc
  have := hprob
  exact ⟨μ,hprob,nonatomic_uniform g μ hi (fun i => (hg i).continuous.measurable)
    b hb hg hfixed hs,hs⟩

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
  classical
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
    have hzero : totalVisits g U 0 = fun _ => 0 := by funext x; simp [totalVisits,pathVisits]
    rw [hzero]
    exact measurable_const
  | succ n ih =>
    rw [funext (fun x => totalVisits_succ g U n x)]
    apply Measurable.add
    · exact measurable_const.mul (measurable_const.ite hU measurable_const)
    · exact Finset.measurable_fun_sum _ fun i _ => ih.comp (hg i)

omit [MeasurableSingletonClass X] in
theorem lintegral_sum_branches (g : A → X → X) (hg : ∀ i, Measurable (g i))
    (μ : Measure X) (hs : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i))
    (V : X → ℝ≥0∞) (hV : Measurable V) :
    ∑ i, ∫⁻ x, V (g i x) ∂μ = (Fintype.card A : ℝ≥0∞) * ∫⁻ x, V x ∂μ := by
  have hcard : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  conv_rhs => arg 2; rw [hs]
  simp only [lintegral_finsetSum_measure,lintegral_smul_measure,lintegral_map hV (hg _),
    smul_eq_mul,← Finset.mul_sum,← mul_assoc,ENNReal.mul_inv_cancel hcard (by simp),one_mul]

omit [MeasurableSingletonClass X] in
/-- The full-word count, averaged over starting points, is exactly (n) times the
unmarked mass times the number of words. -/
theorem lintegral_totalVisits (g : A → X → X) (hg : ∀ i, Measurable (g i))
    (μ : Measure X) (hs : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i))
    (U : Set X) (hU : MeasurableSet U) (n : ℕ) :
    ∫⁻ x, (totalVisits g U n x : ℝ≥0∞) ∂μ =
      (Fintype.card A : ℝ≥0∞)^n * n * μ U := by
  classical
  induction n with
  | zero => simp [totalVisits,pathVisits]
  | succ n ih =>
    have hfun : (fun x => (totalVisits g U (n+1) x : ℝ≥0∞)) =
        fun x => (Fintype.card A : ℝ≥0∞)^(n+1) * U.indicator 1 x +
          ∑ i, (totalVisits g U n (g i x) : ℝ≥0∞) := by
      funext x
      rw [totalVisits_succ]
      by_cases h : x ∈ U <;> simp [h]
    have hm : Measurable (fun x => (totalVisits g U n x : ℝ≥0∞)) :=
      (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_totalVisits g hg U hU n)
    rw [hfun,lintegral_add_left (Measurable.const_mul (measurable_one.indicator hU) _),
      lintegral_const_mul _ (measurable_one.indicator hU),lintegral_indicator_one hU,
      lintegral_finsetSum _ (f := fun i x => (totalVisits g U n (g i x):ℝ≥0∞)) (fun i _ => hm.comp (hg i)),
      lintegral_sum_branches g hg μ hs _ hm,ih]
    push_cast
    ring

omit [MeasurableSingletonClass X] in
/-- Some starting point has average visit count at most the stationary average. -/
theorem exists_start_le_stationary_mean [Nonempty X] (g : A → X → X)
    (hg : ∀ i, Measurable (g i)) (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : μ = ∑ i, (Fintype.card A : ℝ≥0∞)⁻¹ • μ.map (g i))
    (U : Set X) (hU : MeasurableSet U) (n : ℕ) :
    ∃ x, (totalVisits g U n x : ℝ) ≤ (Fintype.card A : ℝ)^n * n * μ.real U := by
  classical
  have hex : ∃ N : ℕ, ∃ x, totalVisits g U n x = N :=
    ⟨_,Classical.arbitrary X,rfl⟩
  obtain ⟨x,hx⟩ := Nat.find_spec hex
  have hmin (y : X) : totalVisits g U n x ≤ totalVisits g U n y := by
    rw [hx]
    exact Nat.find_min' hex ⟨y,rfl⟩
  have h := lintegral_mono (μ := μ) (f := fun _ : X => (totalVisits g U n x : ℝ≥0∞))
    (g := fun y => (totalVisits g U n y : ℝ≥0∞)) (fun y => Nat.cast_le.mpr (hmin y))
  rw [lintegral_const,measure_univ,mul_one,lintegral_totalVisits g hg μ hs U hU n] at h
  exact ⟨x,by simpa [ENNReal.toReal_mul,ENNReal.toReal_pow,measureReal_def] using
    ENNReal.toReal_mono (by finiteness) h⟩

open RecordedPressure

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype A] [Nonempty A] in
/-- Whenever ambiguity occurs only at unmarked inputs, the decoder's ambiguity
count is bounded by the number of visits of the actual physical orbit. -/
theorem ambiguous_le_pathVisits {B : Type*} (g : A → X → X) (U : Set X)
    (label : X → A → B) (step : X → B → X) (amb : X → B → Bool)
    (hstep : ∀ x i, step x (label x i) = g i x) (hamb : ∀ x b, amb x b → x ∈ U)
    (x : X) (w : List A) :
    visits amb step x (record label step x w) ≤ pathVisits g U x w := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [record,visits,pathVisits,hstep]
    apply Nat.add_le_add _ (ih _)
    cases e : amb x (label x i) with
    | false => simp
    | true => simp [hamb x _ e]

omit [MeasurableSingletonClass X] in
/-- Finite-word counting for an actual stationary orbit and all of its possible
records. No estimate on the number of lifted words is an assumption. -/
theorem uniform_recording_bound {B : Type*} [DecidableEq B] [DecidableEq A] [Nonempty X]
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
  obtain ⟨x,hx⟩ := exists_start_le_stationary_mean g hg μ hs U hU n
  let mean := (n:ℝ) * μ.real U
  let good := Finset.univ.filter fun w : Fin n → A =>
    (pathVisits g U x (List.ofFn w) : ℝ) ≤ 2 * mean
  let words := good.image List.ofFn
  have hm : 0 ≤ mean := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hmean : ∑ w : Fin n → A, (pathVisits g U x (List.ofFn w) : ℝ) ≤
      (Finset.univ : Finset (Fin n → A)).card * mean := by
    simpa [totalVisits,mean, mul_assoc] using hx
  have hhalf := half_card_of_mean_le (Finset.univ : Finset (Fin n → A))
    (fun w => (pathVisits g U x (List.ofFn w) : ℝ)) mean hm (fun _ _ => Nat.cast_nonneg _) hmean
  have heq : words.card = good.card := Finset.card_image_of_injective _ List.ofFn_injective
  have hnum : (Fintype.card A : ℝ)^n ≤ 2*(words.card:ℝ) := by
    rw [heq]; simpa [good] using hhalf
  have hY' : ∀ w ∈ words, record label step x w ∈ Y := by
    intro w h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact hY x u
  refine retained_weight_bound words Y (record label step x) weight hv hnum hY' ?_ hweight ?_
  · intro y _
    let fibre := words.filter fun w => record label step x w = y
    rcases fibre.eq_empty_or_nonempty with hem | ⟨w,hw⟩
    · change (fibre.card:ℝ) ≤ _
      simp [hem,Real.rpow_nonneg (Nat.cast_nonneg _) _]
    have hrec := (Finset.mem_filter.mp hw).2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    have hf : fibre ⊆ lifts label step x y := by
      intro u hu
      exact (mem_lifts_iff _ _ _ _ _).2 (Finset.mem_filter.mp hu).2
    have hle := (Finset.card_le_card hf).trans (card_lifts_le label step amb M hlabel x y)
    have hvisit : (visits amb step x y : ℝ) ≤ 2*mean := by
      rw [← hrec]
      apply le_trans _ (Finset.mem_filter.mp ha).2
      exact_mod_cast (ambiguous_le_pathVisits g U label step amb hstep hamb x (List.ofFn a))
    change (fibre.card:ℝ) ≤ _
    calc
      _ ≤ (M:ℝ) ^ visits amb step x y := by exact_mod_cast hle
      _ = (M:ℝ) ^ (visits amb step x y : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hvisit
  · intro w hw
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
    exact hlo x u

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype A] [Nonempty A] in
/-- A finite family of short contracting words has only finitely many fixed points. -/
theorem finite_short_fixed {ι : Type*} [MetricSpace X] (s : Finset ι) (g : ι → X → X)
    (h : ∀ i ∈ s, ∃ b : ℝ≥0, (b:ℝ) < 1 ∧ LipschitzWith b (g i)) :
    {x | ∃ i ∈ s, g i x = x}.Finite := by
  classical
  have hf (i) (hi : i ∈ s) : {x | g i x = x}.Subsingleton := by
    obtain ⟨b,hb,hL⟩ := h i hi
    intro x hx y hy
    change g i x = x at hx
    change g i y = y at hy
    have hd := hL.dist_le_mul x y
    rw [hx,hy] at hd
    by_contra ne
    nlinarith [mul_pos (dist_pos.mpr ne) (sub_pos.mpr hb)]
  apply (s.finite_toSet.biUnion (fun i hi => (hf i hi).finite)).subset
  rintro x ⟨i,hi,hx⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩

omit [MeasurableSingletonClass X] in
/-- Applying the finite cutoffs leaves a decreasing region whose mass tends to
zero, since its intersection is contained in the short-word fixed points. -/
theorem remaining_mass_tendsto_zero {ι : Type*} [MetricSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, μ {x} = 0)
    (s : Finset ι) (g : ι → X → X)
    (hg : ∀ i ∈ s, ∃ b : ℝ≥0, (b:ℝ)<1 ∧ LipschitzWith b (g i))
    (O : Set X) (hO : MeasurableSet O) (W : ℕ → Set X) (hW : ∀ n, MeasurableSet (W n))
    (hcover : {x ∈ O | ∀ i ∈ s, g i x ≠ x} ⊆ ⋃ n, W n) :
    Tendsto (fun n : ℕ => μ.real (O \ ⋃ i < n, W i)) atTop (𝓝 0) := by
  classical
  have : NullSingletonClass μ := ⟨hμ⟩
  let U (n : ℕ) := O \ ⋃ i < n, W i
  have hmeas (n : ℕ) : MeasurableSet (U n) :=
    hO.diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hW i)
  have hmono : Antitone U := by
    intro m n hmn x hx
    refine ⟨hx.1,fun h => hx.2 ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨him,hi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨him.trans_le hmn,hi⟩⟩
  have hrest : (⋂ n, U n) ⊆ {x | ∃ i ∈ s, g i x = x} := by
    intro x hx
    by_contra! h
    have hxO := (Set.mem_iInter.mp hx 0).1
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨hxO,by simpa using h⟩)
    exact (Set.mem_iInter.mp hx (i+1)).2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨i.lt_succ_self,hi⟩⟩)
  have hzero := measure_mono_null hrest ((finite_short_fixed s g hg).measure_zero μ)
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hmeas n).nullMeasurableSet) hmono
    ⟨0,measure_ne_top μ _⟩
  rw [hzero] at hl
  simpa [Function.comp_def,U,measureReal_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

end SmoothDimensionDrop.RecordedDynamics
