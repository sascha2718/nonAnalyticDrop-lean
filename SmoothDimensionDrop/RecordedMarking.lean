module

public import SmoothDimensionDrop.RecordedStage
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Selecting a finite collection of physical marking pieces -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Set Filter Topology MeasureTheory BlockGeometry RecordedPressure IntervalGeometry
open scoped ENNReal NNReal

variable {C J : Type*} {r : ℝ} [Fintype J]
variable (P : RecordedStage.Model C J r)

theorem wordWeight_low {E : Type*} {r q : ℝ} (hr : 0 ≤ r) (hr3 : r ≤ 1/3) (hq : 0 ≤ q)
    (z : E → ℝ) (w : List (Letter E)) :
    (r^q)^w.length ≤ intervalLip (wordMap (branch r z) w)^q := by
  rw [← Real.rpow_mul_natCast hr,mul_comm,Real.rpow_natCast_mul hr]
  exact Real.rpow_le_rpow (pow_nonneg hr _) (wordMap_branch_affine hr hr3 z w).1 hq

theorem partition_pos [Fintype C] (hr : 0 < r) (hr3 : r ≤ 1/3) (q : ℝ) (hq : 0 ≤ q)
    (n : ℕ) : 0 < P.partition q n :=
  (pow_pos (Real.rpow_pos_of_pos hr _) _).trans_le (geometric_le_part P.language
    ⟨_,⟨fun _ => .reset,rfl⟩⟩ _ _ (Real.rpow_pos_of_pos hr _) (wordWeight_low hr.le hr3 hq _) n)

theorem has_pressure [Fintype C] {b : ℝ} (h : P.Valid b) (hr : 0 < r) (hr3 : r ≤ 1/3)
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => Real.log (P.partition q n)/n) atTop (𝓝 p) := by
  have hX : ∀ ω ∈ P.language, ∀ n, (fun j => ω (n+j)) ∈ P.language := fun _ ⟨y,hy⟩ n =>
    hy ▸ ⟨drop n y,(address_drop P y n).trans (funext fun j => congrArg _ (Nat.add_comm j n))⟩
  have hmul (u v : List (Letter (J×C))) := (Real.rpow_le_rpow (intervalLip_nonneg _)
    (intervalLip_append_le_of h.recorded_contracts.maps h.recorded_contracts.bound u v)
      hq).trans_eq
    (Real.mul_rpow (intervalLip_nonneg _) (intervalLip_nonneg _))
  exact exists_pressure P.language ⟨_,⟨fun _ => .reset,rfl⟩⟩ hX _ hmul _
    (Real.rpow_pos_of_pos hr _) (wordWeight_low hr.le hr3 hq _)

theorem partition_exponent [Fintype C] {u t : ℝ} (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hut : u < t) (n : ℕ) :
    P.partition t n ≤ P.partition u n * Real.exp (-(n:ℝ)*((t-u) * (-Real.log (1/3)))) := by
  simp only [partition,part_eq_sum_prefixes,Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  let f := intervalLip (wordMap P.effective (List.ofFn w))
  have hd := wordMap_branch_affine hr.le hr3 P.translation (List.ofFn w)
  have hf : 0 < f := (pow_pos hr _).trans_le hd.1
  have hf' : f ≤ (1/3)^n := by simpa [f,effective] using hd.2.1
  change f^t ≤ f^u * _
  rw [show t = u+(t-u) by ring,Real.rpow_add hf]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hf.le hf' (sub_nonneg.mpr hut.le)).trans_eq
    ?_) (Real.rpow_nonneg hf.le _)
  rw [Real.rpow_def_of_pos (hf.trans_le hf'),Real.log_pow]
  ring_nf

/-- Each new gate adds one distinguished tag; existing tags retain their identity. -/
abbrev Gates (J : Type*) : ℕ → Type _ | 0 => J | n+1 => Option (Gates J n)

instance gatesFintype (J : Type*) [Fintype J] : ∀ n, Fintype (Gates J n)
  | 0 => inferInstanceAs (Fintype J)
  | n+1 => letI := gatesFintype J n; inferInstanceAs (Fintype (Option (Gates J n)))

noncomputable def openMany (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) :
    (n : ℕ) → RecordedStage.Model C (Gates J n) r := Nat.rec P (fun n Q => Q.openOne (W n) (χ n))

theorem openMany_raw (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).raw = P.raw := by
  induction n with
  | zero => rfl
  | succ n ih => exact (openOne_raw _ _ _).trans ih

theorem openMany_attractor (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).attractor = P.attractor :=
  congrArg (fun g => range (project g)) (P.openMany_raw W χ n)

omit [Fintype J] in
theorem openMany_mark (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (P.openMany W χ n).mark x = none ↔ P.mark x = none ∧ ∀ i < n, x ∉ W i := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Nat.forall_lt_succ_right,← and_assoc,← ih]
    change ((P.openMany W χ n).openOne (W n) (χ n)).mark x = none ↔ _
    cases hm : (P.openMany W χ n).mark x <;> simp [openOne,hm]

theorem openMany_valid (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) {b : ℝ} (h : P.Valid b)
    (hfresh : ∀ i, ∀ x ∈ P.attractor, x ∈ W i → P.mark x = none ∧ ∀ j < i, x ∉ W j)
    (hχ : ∀ i, ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W i ↔ x ∈ W i) ∧
      χ i y = (W i).indicator 1 x) (n : ℕ) : (P.openMany W χ n).Valid b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply valid_openOne _ _ _ ih <;> rw [openMany_attractor]
    exacts [fun x hx hxw => (P.openMany_mark W χ n x).mpr (hfresh n x hx hxw),hχ n]

/-- Frozen models have the same stationary measure, after identifying the two
copies of the physical attractor. We count with that single fixed measure. -/
theorem frozen_uniform_bound {J' : Type*} [Fintype J'] [Fintype C]
    (Q : RecordedStage.Model C J' r) {b : ℝ} (h : P.Valid b) (hQ : Q.Valid b)
    (hraw : Q.raw = P.raw) (hr : 0 ≤ r) (hr3 : r ≤ 1/3)
    (μ : Measure P.attractor) [IsProbabilityMeasure μ]
    (hs : μ = ∑ i, (Fintype.card (Letter C) : ℝ≥0∞)⁻¹ • μ.map (P.rawOn h i))
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (Fintype.card (Letter C) : ℝ)^n * (r^q)^n ≤
      2 * ((1 + Fintype.card C : ℕ):ℝ)^(2*(n:ℝ)*μ.real {x : P.attractor | Q.mark x = none}) *
        Q.partition q n := by
  classical
  have hK : P.attractor = Q.attractor := congrArg (fun g => range (project g)) hraw.symm
  let e : P.attractor → Q.attractor := fun x => ⟨x.1,hK ▸ x.2⟩
  have he : Measurable e := continuous_subtype_val.subtype_mk (fun x => hK ▸ x.2) |>.measurable
  let m := (Fintype.card (Letter C) : ℝ≥0∞)⁻¹
  have hstat : μ.map e = ∑ i, m • (μ.map e).map (Q.rawOn hQ i) := by
    nth_rw 1 [hs]
    rw [Measure.map_finset_sum' he.aemeasurable]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_smul _ he.aemeasurable,
      Measure.map_map he (P.rawOn_lipschitz h i).continuous.measurable,
      Measure.map_map (Q.rawOn_lipschitz hQ i).continuous.measurable he]
    congr 2
    exact funext fun x => Subtype.ext (congrFun (congrFun hraw i) x).symm
  have H := RecordedDynamics.uniform_recording_bound (Q.rawOn hQ)
    (fun i => (Q.rawOn_lipschitz hQ i).continuous.measurable) (μ.map e) hstat
    {x : Q.attractor | Q.mark x = none} (Q.open_unmarked hQ).measurableSet
    (fun x a => Q.label x a) Q.step Q.ambiguous (1+Fintype.card C) n (by omega)
    (fun x i => Subtype.ext (Q.step_label hQ x _))
    (fun x a ha => (of_decide_eq_true ha).1) Q.label_fibre (Q.appliedWords n)
    (fun v => intervalLip (wordMap Q.effective v.reverse)^q) ((r^q)^n)
    (pow_nonneg (Real.rpow_nonneg hr _) _) (Q.record_mem_applied hQ n)
    (fun v _ => Real.rpow_nonneg (intervalLip_nonneg _) _)
    (fun x v => Eq.trans_le (by simp [record_length])
      (wordWeight_low hr hr3 hq _ _))
  rw [partition,← Q.sum_applied n]
  rw [measureReal_def,Measure.map_apply he (Q.open_unmarked hQ).measurableSet,← mul_assoc] at H
  exact H

/-- A clopen subset of a compact physical set realised by an ambient smooth
plateau. Every point of the complement has an open margin from its support. -/
theorem ambient_plateau {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (U : Set K)
    (hU : IsClopen U) :
    ∃ (W : Set ℝ) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x : K, (x:ℝ) ∈ W ↔ x ∈ U) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, (y ∈ W ↔ x ∈ W) ∧ χ y = W.indicator 1 x) ∧
      IsCompact (K ∩ W) ∧ IsCompact (K \ W) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := (Subtype.val : K → ℝ) '' U
  let B := (Subtype.val : K → ℝ) '' Uᶜ
  have ha : IsCompact A := hU.isClosed.isCompact.image continuous_subtype_val
  have hb : IsCompact B := hU.compl.isClosed.isCompact.image continuous_subtype_val
  have hsub : A ⊆ Bᶜ := subset_compl_comm.mp (image_compl_subset Subtype.val_injective)
  have hAI : A ⊆ Ioo (-1) 2 := fun _ ⟨x,_,hx⟩ =>
    hx ▸ ⟨by linarith [(hKI x.2).1],by linarith [(hKI x.2).2]⟩
  obtain ⟨V,hV,hAV,hcV⟩ := normal_exists_closure_subset ha.isClosed
    (hb.isClosed.isOpen_compl.inter isOpen_Ioo) (subset_inter hsub hAI)
  obtain ⟨W,hw,haW,hcW⟩ := normal_exists_closure_subset ha.isClosed hV hAV
  obtain ⟨χ,hs,-,hsupp,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure hcW
  have hχ (x) (hx : x ∈ W) : χ x = 1 := (hone x).mp (subset_closure hx)
  have hcb : closure (Function.support χ) ⊆ Bᶜ ∩ Ioo (-1) 2 := hsupp ▸ hcV
  have hc : closure (Function.support χ) ⊆ Bᶜ := hcb.trans inter_subset_left
  have hcomp : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-1:ℝ) 2) isCompact_Icc
    (subset_closure.trans (hcb.trans (inter_subset_right.trans Ioo_subset_Icc_self)))
  have hWs : W ⊆ Function.support χ := fun x hx => by simp [hχ x hx]
  have hi (x : K) : (x:ℝ) ∈ W ↔ x ∈ U := ⟨fun hx => by_contra fun hu =>
    hc (subset_closure (hWs hx)) ⟨x,hu,rfl⟩,fun hx => haW ⟨x,hx,rfl⟩⟩
  have hU' : (Subtype.val ⁻¹' W : Set K) = U := Set.ext hi
  refine ⟨W,χ,hs,hcomp,hi,fun x hx => ?_,by rwa [← Subtype.image_preimage_coe,hU'],
    by rwa [sdiff_eq,← Subtype.image_preimage_coe,preimage_compl,hU']⟩
  by_cases hxw : x ∈ W
  · filter_upwards [hw.mem_nhds hxw] with y hy
    simp [hy,hxw,hχ y hy]
  · have hxb : x ∈ B := ⟨⟨x,hx⟩,fun he => hxw ((hi _).mpr he),rfl⟩
    have hout : x ∉ closure (Function.support χ) := fun h => hc h hxb
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with y hy
    have hm : y ∉ Function.support χ := fun hh => hy (subset_closure hh)
    simp [hxw,show y ∉ W from fun h => hm (hWs h),Function.notMem_support.mp hm]

open Classical in
/-- All nonempty full words shorter than the return threshold. -/
noncomputable def shortWords (A : Type*) [Fintype A] (L : ℕ) : Finset (List A) :=
  (Finset.Ico 1 L).biUnion fun n => Finset.univ.image (@List.ofFn A n)

theorem mem_shortWords {A : Type*} [Fintype A] (L : ℕ) (v : List A) :
    v ∈ shortWords A L ↔ 0 < v.length ∧ v.length < L := by
  simp only [shortWords,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image,Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨n,⟨h1,h2⟩,f,rfl⟩; simp; omega
  · intro h; exact ⟨v.length,⟨by omega,h.2⟩,v.get,List.ofFn_get _⟩

/-- Smooth ambient plateaus of disjoint clopen pieces of the unmarked part of the attractor.
No piece returns to itself along a word shorter than `L`. -/
structure PatchFamily (L : ℕ) where
  W : ℕ → Set ℝ
  χ : ℕ → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  fresh : ∀ i, ∀ x ∈ P.attractor, x ∈ W i → P.mark x = none ∧ ∀ j < i, x ∉ W j
  flat : ∀ i, ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W i ↔ x ∈ W i) ∧
    χ i y = (W i).indicator 1 x
  on : ∀ i, IsCompact (P.attractor ∩ W i)
  off : ∀ i, IsCompact (P.attractor \ W i)
  no_return : ∀ i (v : List (Letter C)), 0 < v.length → v.length < L →
    ∀ x ∈ P.attractor, x ∈ W i → wordMap P.raw v x ∉ W i

theorem find_patches [Fintype C] [TotallyDisconnectedSpace P.attractor]
    [CompactSpace P.attractor] {b : ℝ} (h : P.Valid b) (L : ℕ) (x₀ : P.attractor)
    (hx : ∀ v ∈ shortWords (Letter C) L, wordMap P.raw v x₀ ≠ x₀)
    (μ : Measure P.attractor) [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0) :
    ∃ d : P.PatchFamily L, (P.mark x₀ = none → (x₀:ℝ) ∈ d.W 0) ∧
      Tendsto (fun j : ℕ => μ.real {x : P.attractor | (P.openMany d.W d.χ j).mark x = none})
        atTop (𝓝 0) := by
  let S := shortWords (Letter C) L
  let g (v : List (Letter C)) (x : P.attractor) : P.attractor :=
    ⟨wordMap P.raw v x,(P.isAttractor h).wordMap_mem v x.2⟩
  have hg (v) : LipschitzWith ⟨b^v.length,pow_nonneg h.nonneg _⟩ (g v) :=
    LipschitzWith.of_dist_le_mul fun x y => abs_sub_le_pow_mul h.full_contracts.maps
      h.full_contracts.bound _ ((P.isAttractor h).subset_I x.2) ((P.isAttractor h).subset_I y.2)
  let U := {x : P.attractor | P.mark x = none}
  have hcont (i) (_ : i ∈ S) : Continuous (g i) := (hg i).continuous
  obtain ⟨V,hxV,hd,hV,hcover⟩ := exists_return_cover S g U (P.open_unmarked h) x₀
    (fun v hv he => hx v hv (congrArg Subtype.val he)) hcont
  choose W χ hs hc he hflat hon hoff using fun i =>
    ambient_plateau (P.compact_attractor h) (P.isAttractor h).subset_I (V i) (hV i).1
  let d : P.PatchFamily L := {
    W := W, χ := χ, smooth := hs, compact := hc, flat := hflat, on := hon, off := hoff
    fresh := fun i x hx hw => ⟨(hV i).2.1 ((he i ⟨x,hx⟩).mp hw),fun j hj hwj =>
      Set.disjoint_left.mp (hd hj.ne) ((he j ⟨x,hx⟩).mp hwj) ((he i ⟨x,hx⟩).mp hw)⟩
    no_return := fun i v hv hvL x hx hi hvx => Set.disjoint_left.mp
      ((hV i).2.2 v ((mem_shortWords L v).mpr ⟨hv,hvL⟩))
      ⟨⟨x,hx⟩,(he i ⟨x,hx⟩).mp hi,rfl⟩ ((he i (g v ⟨x,hx⟩)).mp hvx) }
  refine ⟨d,fun hx => (he 0 x₀).mpr (hxV hx),?_⟩
  have hcontract (v) (hv : v ∈ S) : ∃ b : ℝ≥0, (b:ℝ)<1 ∧ LipschitzWith b (g v) :=
    ⟨⟨b^v.length,pow_nonneg h.nonneg _⟩,
      pow_lt_one₀ h.nonneg h.lt_one ((mem_shortWords L v).mp hv).1.ne',hg v⟩
  have H := RecordedDynamics.remaining_mass_tendsto_zero μ hμ S g hcontract U
    (P.open_unmarked h).measurableSet V (fun i => (hV i).1.isOpen.measurableSet) hcover
  refine H.congr fun j => congrArg μ.real ?_
  ext x
  change (_ ∧ ¬ _) ↔ (P.openMany W χ j).mark x = none
  rw [openMany_mark]
  simp only [Set.mem_iUnion,not_exists]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => (he i x).not.symm

omit [Fintype J] in
theorem openMany_cutoffs (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (H : (ℝ → ℝ) → Prop)
    (hP : ∀ j, H (P.cutoff j)) (hχ : ∀ j, H (χ j)) (n : ℕ) :
    ∀ j, H ((P.openMany W χ n).cutoff j) := by
  induction n with
  | zero => exact hP
  | succ n ih => rintro (_|i); exacts [hχ n,ih i]

omit [Fintype J] in
theorem openMany_affine (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (hD : MapsTo (P.effective .reset) I gap)
    (hP : ∀ e, MapsTo (P.effective (.tag e)) I gap) (n : ℕ) :
    MapsTo ((P.openMany W χ n).effective .reset) I gap ∧
      ∀ e, MapsTo ((P.openMany W χ n).effective (.tag e)) I gap := by
  induction n with
  | zero => exact ⟨hD,hP⟩
  | succ n ih =>
    refine ⟨ih.1,fun e => ?_⟩
    rw [show (P.openMany W χ (n+1)).effective (.tag e) = _ from openOne_effective _ _ _ _]
    rcases e with ⟨_|j,c⟩
    exacts [ih.1,ih.2 (j,c)]

end SmoothDimensionDrop.RecordedStage.Model
