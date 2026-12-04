module

public import SmoothDimensionDrop.RecordedBlockSelection
public import SmoothDimensionDrop.RecordedDimension
public import SmoothDimensionDrop.StageStability

@[expose] public section

/-! # A positive recorded pressure produces dimension on almost every nearby coefficient vector -/

namespace SmoothDimensionDrop.RecordedStage

open Filter Topology Set MeasureTheory BlockGeometry RecordedPressure
open scoped ENNReal NNReal

/-- A lower bound for secants gives the same lower bound for extended distances. -/
theorem edist_lower {g : ℝ → ℝ} {m : ℝ≥0} {x y : ℝ} (h : (m : ℝ) * |x - y| ≤ |g x - g y|) :
    (m : ℝ≥0∞) * edist x y ≤ edist (g x) (g y) := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul m.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- Positive recorded pressure supplies a finite window and positive block weights with sum of
their `u`-powers greater than one, which bound the secants of the block maps from below for
every translation. The effective words lift to actual raw concatenations. -/
theorem select_positive_blocks {A E : Type*} [Fintype E] (rec : (ℕ → A) → Letter E) (reset : A)
    (k : ℕ) (hlook : ∀ x y, (∀ j ≤ k, x j = y j) → rec x = rec y)
    (hreset : ∀ x, x 0 = reset → rec x = .reset) {r : ℝ} (hr : 0 < r) (hr3 : r < 1/3)
    (z₀ : E → ℝ) (u : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (hpressure : Tendsto (fun n : ℕ => Real.log (part (range (recordStream rec))
      (fun w => intervalLip (wordMap (branch r z₀) w) ^ (u : ℝ)) n)/(n : ℝ)) atTop (𝓝 p)) :
    ∃ n : ℕ, let B := ↥(prefixes (range (recordStream rec)) n)
      ∃ (raw : B → Fin (n+2*k+1) → A) (word : B → Fin (n+2*k+1) → Letter E) (m : B → ℝ≥0),
        Function.Injective word ∧ (∀ x, recordStream rec (flatten raw x) = flatten word x) ∧
        (∀ i, 0 < m i) ∧ (∀ i, m i ≤ 1) ∧ 1 < ∑ i, m i ^ (u : ℝ) ∧ ∀ z i x y,
          (m i : ℝ≥0∞)*edist x y ≤
            edist (blockEval (branch r z) word i x) (blockEval (branch r z) word i y) := by
  classical
  let X := range (recordStream rec)
  let L (w : List (Letter E)) := intervalLip (wordMap (branch r z₀) w)
  let Z := part X (fun w => L w ^ (u : ℝ))
  have hL (w) := wordMap_branch_affine hr.le hr3.le z₀ w
  have hLpos (w) : 0 < L w := (pow_pos hr _).trans_le (hL w).1
  let a₀ := r^(2*k+1)
  have hapos : 0 < a₀ := pow_pos hr _
  have hal : a₀ ≤ 1 := pow_le_one₀ hr.le (by linarith)
  have hZ (n : ℕ) : 0 < Z n := by
    let raw : ℕ → A := fun _ => reset
    let v : Fin n → Letter E := fun i => recordStream rec raw i
    have hv : Occurs X v := ⟨_,⟨raw,rfl⟩,fun _ => rfl⟩
    unfold Z part
    apply Finset.sum_pos'
    · intro w _
      split_ifs <;> first | positivity | exact Real.rpow_nonneg (hLpos _).le _
    · exact ⟨v, Finset.mem_univ _,
        by simpa [hv] using Real.rpow_pos_of_pos (hLpos (List.ofFn v)) (u : ℝ)⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (Z n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hp))
    filter_upwards [hpressure.eventually (lt_mem_nhds (half_lt_self hp)), eventually_gt_atTop 0]
      with n hn hn0
    rw [lt_div_iff₀ (by exact_mod_cast hn0)] at hn
    linarith
  obtain ⟨n,hn⟩ := (((Real.tendsto_exp_atTop.comp hlog).congr fun n => Real.exp_log (hZ n)
    ).eventually_gt_atTop (a₀ ^ (u : ℝ))⁻¹).exists
  let W := prefixes X n
  let B := ↥W
  have hrep (b : B) : ∃ x, ∀ i : Fin n, recordStream rec x i = b.1 i := by
    have hb : Occurs X b.1 := (Finset.mem_filter.mp b.2).2
    obtain ⟨_,⟨x,rfl⟩,H⟩ := hb
    exact ⟨x,H⟩
  choose rep hRep using hrep
  obtain ⟨raw,word,hi,hfirst,hconcat⟩ := synchronized_family rec reset .reset k n hlook hreset
    (fun b : B => b.1) Subtype.val_injective rep hRep
  let m (i : B) := Real.toNNReal (a₀ * L (List.ofFn i.1))
  have hmi (i : B) : (m i : ℝ) = a₀*L (List.ofFn i.1) :=
    Real.coe_toNNReal _ (mul_nonneg hapos.le (hLpos _).le)
  refine ⟨n,raw,word,m,hi,hconcat,?_,?_,?_,fun z i x y => edist_lower ?_⟩
  · intro i; exact_mod_cast (show (0 : ℝ) < m i by rw [hmi]; exact mul_pos hapos (hLpos _))
  · intro i
    exact_mod_cast (show (m i : ℝ) ≤ 1 by
      rw [hmi]; exact (mul_le_of_le_one_left (hLpos _).le hal).trans
        ((hL _).2.1.trans (pow_le_one₀ (by norm_num) (by norm_num))))
  · have hsum : (∑ i : B, L (List.ofFn i.1) ^ (u : ℝ)) = Z n := by
      rw [show Z n = ∑ w ∈ W, L (List.ofFn w) ^ (u : ℝ) from part_eq_sum_prefixes _ _ _]
      exact Finset.sum_coe_sort W (fun w => L (List.ofFn w) ^ (u : ℝ))
    have H : 1 < a₀^(u : ℝ)*Z n := by
      have ha' : 0 < a₀^(u : ℝ) := Real.rpow_pos_of_pos hapos _
      simpa only [mul_comm (Z n) (a₀^(u : ℝ))] using (inv_lt_iff_one_lt_mul₀ ha').mp hn
    exact_mod_cast (show (1:ℝ) < ∑ i : B, ((m i : ℝ) ^ (u : ℝ)) by
      simp_rw [hmi,Real.mul_rpow hapos.le (hLpos _).le, ← Finset.mul_sum, hsum]
      exact H)
  let v := List.ofFn i.1
  let w := List.ofFn fun j : Fin (2*k+1) => word i (j.natAdd n)
  have hw : List.ofFn (word i) = v ++ w :=
    (List.ofFn_add (n := n) (m := 2*k+1)).trans
      (congrArg (· ++ w) (List.ofFn_inj.2 (funext (hfirst i))))
  have hw' := wordMap_branch_affine hr.le hr3.le z w
  change _ ≤ |wordMap (branch r z) (List.ofFn (word i)) x -
    wordMap (branch r z) (List.ofFn (word i)) y|
  rw [hw, wordMap_append, Function.comp_apply, Function.comp_apply,
    (wordMap_branch_affine hr.le hr3.le z v).2.2, hw'.2.2, hmi, intervalLip_branch z z₀,
    mul_comm a₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simpa [w] using hw'.1)
    (abs_nonneg _)) (hLpos _).le

namespace Model

variable {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
variable (P : Model C J r)

noncomputable def firstRecord (v : ℕ → Letter C) : Letter (J × C) := P.address v 0

omit [Fintype C] in
theorem firstRecord_stream : recordStream P.firstRecord = P.address := by
  funext v n
  exact (congrFun (P.address_drop v n) 0).trans (congrArg _ (Nat.zero_add n))

/-- A single finite initial part of the raw address determines its first effective letter. -/
theorem firstRecord_lookahead {b : ℝ} (h : P.Valid b) :
    ∃ k, ∀ x y, (∀ j ≤ k, x j = y j) → P.firstRecord x = P.firstRecord y := by
  obtain ⟨δ,hδ,H⟩ := uniform_flatness (P.compact_attractor h) P.mark
    (fun x hx => (h.flat x hx).mono fun _ hh => hh.1)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ h.lt_one
  refine ⟨k,?_⟩
  intro x y he
  have hp : |project P.raw (drop 1 y)-project P.raw (drop 1 x)| ≤ b^k := by
    apply project_distance_of_prefix h.full_contracts h.nonneg h.lt_one
    intro i; exact (he (i.val+1) (by omega)).symm
  have H' : P.mark (project P.raw (drop 1 y)) = P.mark (project P.raw (drop 1 x)) :=
    (H _ ⟨_,rfl⟩ _ (hp.trans_lt hk)).self_of_nhds
  change P.label _ (x 0) = P.label _ (y 0)
  rw [he 0 (Nat.zero_le _)]
  cases y 0 <;> simp [label,H']

/-- Positive recorded pressure at exponent `u < 1` supplies a whole coefficient
neighbourhood each of whose nonempty open subsets contains coefficients for which the
physical attractor has Hausdorff dimension at least `u`. -/
theorem positive_pressure_lower_dimension {β : ℝ}
    (hst : ∀ᶠ z in 𝓝 P.translation,
      (P.withCoefficients z).Valid β ∧ (P.withCoefficients z).address = P.address)
    (hr : 0 < r) (hr3 : r < 1/3)
    (hgap : ∀ a, a ≠ .old → MapsTo (P.effective a) I gap)
    (u : ℝ≥0) (hu : u < 1) {p : ℝ} (hp : 0 < p)
    (hpressure : Tendsto (fun n : ℕ => Real.log (part P.language
      (fun w => intervalLip (wordMap P.effective w) ^ (u : ℝ)) n)/(n:ℝ)) atTop (𝓝 p)) :
    ∃ W ∈ 𝓝 P.translation, ∀ V, IsOpen V → V.Nonempty → V ⊆ W →
      ∃ z ∈ V, (u : ℝ≥0∞) ≤ dimH (P.withCoefficients z).attractor := by
  classical
  let R := P.withCoefficients
  let T := {z : J × C → ℝ | (R z).Valid β ∧ (R z).address = P.address ∧
    ∀ a, a ≠ .old → MapsTo ((R z).effective a) I gap}
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc (a : Letter (J × C)) : Continuous fun p : (J × C → ℝ) × I => (R p.1).effective a p.2 := by
    cases a <;> simp only [R, effective, withCoefficients, branch, seed] <;> fun_prop
  have hT : T ∈ 𝓝 P.translation := by
    filter_upwards [hst, eventually_all.2 fun a => eventually_imp_distrib_left.2 fun ha =>
      isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun z (x : I) => (R z).effective a x ∈ gap) fun x _ =>
          (hc a).continuousAt.eventually_mem
            (isOpen_Ioo.mem_nhds (hgap a ha x.2))] with z hz hgz
    exact ⟨hz.1, hz.2, fun a ha x hx => hgz a ha ⟨x, hx⟩ trivial⟩
  have h₀ : P.Valid β := (mem_of_mem_nhds hT).1
  obtain ⟨k,hk⟩ := P.firstRecord_lookahead h₀
  have hrst (v) (hv : v 0 = Letter.reset) : P.firstRecord v = Letter.reset := by
    simp [firstRecord,address,hv,label]
  obtain ⟨n,raw,word,m,hinj,hconcat,hpos,hle,hZ,hbl⟩ := select_positive_blocks P.firstRecord
    (.reset : Letter C) k hk hrst hr hr3 P.translation u hp
    (by rw [P.firstRecord_stream]; exact hpressure)
  refine ⟨T,hT,fun V hV ⟨z₁,hz₁⟩ hVT => ?_⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV z₁ hz₁
  let Q := fun i => Metric.ball (z₁ i) δ
  have hQV : univ.pi Q ⊆ V := ball_pi z₁ hδ ▸ hball
  have (i : J × C) : SigmaFinite ((sliceMeasure (Q i)).map Subtype.val) := by
    rw [sliceMeasure_map]; infer_instance
  have H := Measure.pi_map_pi (μ := fun i => sliceMeasure (Q i))
    fun i => measurable_subtype_coe.aemeasurable
  simp_rw [sliceMeasure_map,← Measure.restrict_pi_pi] at H
  have : NeZero (Measure.pi fun i => sliceMeasure (Q i)) := ⟨fun h0 => by
    rw [h0,Measure.map_zero,eq_comm,Measure.restrict_eq_zero] at H
    exact (show 0 < volume (univ.pi Q) by simp [Q,volume_pi_pi]; positivity).ne' H⟩
  have hzT (z : ∀ i, Q i) : (fun i => (z i : ℝ)) ∈ T := hVT (hQV fun i _ => (z i).2)
  obtain ⟨z,hz⟩ := (synchronized_dimension Q (fun _ => Metric.isBounded_ball) hr.le hr3
    h₀.nonneg h₀.lt_one (fun z => (hzT z).1.recorded_contracts) (fun z => (hzT z).2.2) word hinj
    ⟨r,hr.le⟩ hr (show r ≤ 1 by linarith) (fun z a x _ y _ => edist_lower (by
      have h := wordMap_branch_affine hr.le hr3.le (fun i => (z i : ℝ)) [a]
      simp only [wordMap_cons,wordMap_nil,Function.comp_id,List.length_singleton,pow_one] at h
      rw [h.2.2]; exact mul_le_mul_of_nonneg_right h.1 (abs_nonneg _)))
    m hpos hle (fun z i x _ y _ => hbl _ i x y) u hu hZ _
    (fun z => ((R _).compact_attractor (hzT z).1).measurableSet) fun z x =>
      (R _).project_effective_mem (hzT z).1 ⟨flatten raw x, by
        rw [(hzT z).2.1,← P.firstRecord_stream]; exact hconcat x⟩).exists
  exact ⟨fun i => z i,hQV fun i _ => (z i).2,hz⟩

end Model

end SmoothDimensionDrop.RecordedStage
