module

public import SmoothDimensionDrop.FiniteBlockDimension
public import SmoothDimensionDrop.Marker

@[expose] public section

/-! # A positive recorded pressure produces dimension on almost every nearby coefficient vector -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Filter Topology Set MeasureTheory BlockGeometry RecordedPressure
open scoped ENNReal NNReal ContDiff

variable {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]
variable (P : Model O C J)

noncomputable def firstRecord (v : ℕ → Letter O C) : Letter O (J × C) := P.address v 0

omit [Fintype O] [Fintype C] in
theorem firstRecord_stream : recordStream P.firstRecord = P.address := by
  funext v n
  change P.address (BlockGeometry.drop n v) 0 = P.address v n
  have hd : BlockGeometry.drop n v = drop v n := by funext i; simp [BlockGeometry.drop,drop,Nat.add_comm]
  rw [hd,P.address_drop]; simp [drop]

/-- A single finite initial part of the raw address determines its first effective letter. -/
theorem firstRecord_lookahead {b : ℝ} (h : P.Valid b) :
    ∃ k, ∀ x y, (∀ j ≤ k, x j = y j) → P.firstRecord x = P.firstRecord y := by
  obtain ⟨δ,hδ,H⟩ := uniform_flatness (P.compact_attractor h) P.mark
    (fun x hx => (h.flat x hx).mono fun _ hh => hh.1)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ h.lt_one
  refine ⟨k,?_⟩
  intro x y he
  have hp : |project P.raw (drop y 1)-project P.raw (drop x 1)| ≤ b^k := by
    apply project_distance_of_prefix h.full_contracts h.nonneg h.lt_one
    intro i; exact (he (1+i.val) (by omega)).symm
  have H' : P.mark (project P.raw (drop y 1)) = P.mark (project P.raw (drop x 1)) :=
    (H _ ⟨_,rfl⟩ _ (hp.trans_lt hk)).self_of_nhds
  change P.label _ (x 0) = P.label _ (y 0)
  rw [he 0 (Nat.zero_le _)]
  cases y 0 <;> simp [label,H']

omit [Fintype O] [Fintype C] [Fintype J] in
theorem effective_value_continuous {Θ : Type*} [TopologicalSpace Θ] (v : Θ → J × C → ℝ)
    (hv : Continuous v) (hF : ∀ i, ContinuousOn (P.original i) I) (a : Letter O (J × C)) :
    Continuous (fun p : Θ × I => (P.withCoefficients (v p.1)).effective a p.2) := by
  cases a with
  | old i => exact (hF i).domRestrict.comp continuous_snd
  | reset => exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add continuous_const
  | tag e =>
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add continuous_const).add
      (((continuous_apply e).comp hv).comp continuous_fst)

private theorem affine_deriv (r d : ℝ) (x : I) :
    derivWithin (fun y : ℝ => r*y+d) I x = r := by
  simpa using (((hasDerivAt_id (x:ℝ)).const_mul r).add_const d).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) x x.2)

omit [Fintype O] [Fintype C] [Fintype J] in
theorem effective_derivative_continuous {Θ : Type*} [TopologicalSpace Θ] (v : Θ → J × C → ℝ)
    {α : ℝ} (hF : ∀ i, RegularBranch α (P.original i)) (a : Letter O (J × C)) :
    Continuous fun p : Θ × I => derivWithin ((P.withCoefficients (v p.1)).effective a) I p.2 := by
  cases a with
  | old i =>
    exact (((hF i).2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).domRestrict).comp continuous_snd
  | reset =>
    change Continuous fun p : Θ × I => derivWithin (fun x => P.ratio*x+P.offset) I p.2
    simp_rw [affine_deriv]
    exact continuous_const
  | tag e =>
    change Continuous fun p : Θ × I => derivWithin (fun x => P.ratio*x+P.offset+v p.1 e) I p.2
    simp_rw [add_assoc,affine_deriv]
    exact continuous_const

omit [Fintype O] [Fintype C] [Fintype J] in
theorem moving_effective_regular {α b : ℝ} (hF : ∀ i, RegularBranch α (P.original i))
    (hr : 0 < P.ratio) (hr' : P.ratio < 1) (z : J × C → ℝ) (hg : Contracts (P.withCoefficients z).effective b) :
    ∀ a, RegularBranch α ((P.withCoefficients z).effective a) := by
  rintro (i|_|e)
  · exact hF i
  · exact Marker.affine_regular hr hr' (hg.maps .reset)
  · have he : (P.withCoefficients z).effective (.tag e) = fun x => P.ratio*x+(P.offset+z e) := by
      funext x; exact add_assoc .. 
    rw [he]
    exact Marker.affine_regular hr hr' (he ▸ hg.maps (.tag e))


/-- Compact containment of the effective added images in the gap persists
uniformly under small changes of the translation parameters. -/
theorem gap_neighbourhood (G : Feasible P.original)
    (hg : ∀ a, component a = none → MapsTo (P.effective a) I (interior G.gap)) :
    ∀ᶠ z in 𝓝 P.translation, ∀ a, component a = none → MapsTo ((P.withCoefficients z).effective a) I G.gap := by
  classical
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Filter.eventually_all.mpr
  intro a
  by_cases ha : component a = none
  · let S := (fun p : (J × C → ℝ) × I => (P.withCoefficients p.1).effective a p.2) ⁻¹' interior G.gap
    have hS : IsOpen S := isOpen_interior.preimage (P.effective_value_continuous id continuous_id G.cont a)
    have hsub : ({P.translation} : Set (J × C → ℝ)) ×ˢ (univ : Set I) ⊆ S := by
      rintro ⟨z,x⟩ ⟨hz,_⟩
      obtain rfl : z = P.translation := hz
      exact hg a ha x.2
    obtain ⟨U,V,hU,_,hz,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hS hsub
    filter_upwards [hU.mem_nhds (hz (mem_singleton _))] with z hzu _ x hx
    exact interior_subset (s := G.gap) (hUV (show (z,(⟨x,hx⟩ : I)) ∈ U ×ˢ V from ⟨hzu,hV (mem_univ _)⟩))
  · exact Eventually.of_forall fun _ h => (ha h).elim

/-- Positive recorded pressure at exponent `u < 1` supplies a whole
coefficient neighbourhood on each of whose boxes almost every physical
attractor has Hausdorff dimension at least `u`. -/
theorem positive_pressure_lower_dimension [Nonempty (J × C)] {α b : ℝ}
    (hα : 0 < α) (hF : ∀ i, RegularBranch α (P.original i)) (h : P.Valid b)
    (hr : 0 < P.ratio) (hr3 : P.ratio < 1/3) (G : Feasible P.original)
    (hgap : ∀ a, component a = none → MapsTo (P.effective a) I (interior G.gap))
    (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (hc : ∀ j, HasCompactSupport (P.cutoff j))
    {η : ℝ} (hη : 0 < η)
    (hm : ∀ c, MapsTo (P.raw (.tag c)) I (Icc η (1-η)))
    (he : ∀ e, MapsTo (P.effective (.tag e)) I (Icc η (1-η)))
    (u : ℝ≥0) (hu : u < 1) {p : ℝ} (hp : 0 < p)
    (hpressure : Tendsto (fun n : ℕ => Real.log (part P.language
      (fun w => intervalLip (wordMap P.effective w) ^ (u : ℝ)) n)/(n:ℝ)) atTop (𝓝 p)) :
    ∃ W ∈ 𝓝 P.translation, ∀ (Q : J × C → Set ℝ), (∀ i, Bornology.IsBounded (Q i)) →
      univ.pi Q ⊆ W →
      ∀ᵐ z ∂Measure.pi (fun i => sliceMeasure (Q i)),
        (u : ℝ≥0∞) ≤ dimH (P.withCoefficients (fun i => (z i : ℝ))).attractor := by
  classical
  let R := P.withCoefficients
  obtain ⟨β,hβ,hβ',hst⟩ := P.stable_neighbourhood h hs hc hη hm he
  let T := {z : J × C → ℝ | (R z).Valid β ∧ (R z).address = P.address ∧
    ∀ a, component a = none → MapsTo ((R z).effective a) I G.gap}
  have hT : T ∈ 𝓝 P.translation := by
    filter_upwards [hst,P.gap_neighbourhood G hgap] with z hz hgz
    exact ⟨hz.1,hz.2,hgz⟩
  let z₀ : T := ⟨P.translation,mem_of_mem_nhds hT⟩
  let f (z : T) := (R z.1).effective
  have hr1 : P.ratio < 1 := by linarith
  have hf (z : T) := P.moving_effective_regular hF hr hr1 z.1 z.2.1.recorded_contracts
  obtain ⟨k,hk⟩ := P.firstRecord_lookahead h
  have hrst (v) (hv : v 0 = Letter.reset) : P.firstRecord v = Letter.reset := by simp [firstRecord,address,hv,label]
  have hPress : Tendsto (fun n : ℕ => Real.log (part (range (recordStream P.firstRecord))
      (fun w => intervalLip (wordMap (f z₀) w) ^ (u : ℝ)) n)/(n:ℝ)) atTop (𝓝 p) := by
    rw [P.firstRecord_stream]; exact hpressure
  have : Nonempty (Letter O (J×C)) := ⟨.reset⟩
  obtain ⟨n,raw,word,m,hinj,hreset,hconcat,hpos,hle,hZ,hbds⟩ :=
    select_positive_blocks P.firstRecord (.reset : Letter O C) .reset k hk hrst f hα hf
      (P.effective_value_continuous Subtype.val continuous_subtype_val G.cont)
      (P.effective_derivative_continuous Subtype.val hF) z₀ u hp hPress
  rw [nhds_subtype,Filter.eventually_comap] at hbds
  obtain ⟨a,_,_,ha,_,_,_,_,hlo,_⟩ := IntervalGeometry.generator_bounds (hf z₀)
  let c : ℝ≥0 := ⟨min a 1, (lt_min ha zero_lt_one).le⟩
  have hcp : 0 < c := lt_min ha zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlow (z : T) (i) (x) (hx : x ∈ I) (y) (hy : y ∈ I) :
      (c : ℝ≥0∞)*edist x y ≤ edist (f z i x) (f z i y) := by
    have hdist : edist (f z i x) (f z i y) = edist (f z₀ i x) (f z₀ i y) := by
      cases i <;> simp [f,R,effective,branch,withCoefficients]
    rw [hdist]
    obtain ⟨v,hv,hsec⟩ := IntervalGeometry.secant ((hf z₀ i).2.1) hx hy
    have H : (c : ℝ)*|x-y| ≤ |f z₀ i x-f z₀ i y| :=
      hsec ▸ (mul_le_mul_of_nonneg_right ((min_le_left a 1).trans (hlo i v hv)) (abs_nonneg _))
    simpa only [edist_dist,Real.dist_eq,ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal]
      using ENNReal.ofReal_le_ofReal H
  let W := T ∩ {z | ∀ v : T, ↑v = z → ∀ i, ∀ x ∈ I, ∀ y ∈ I,
    (m i : ℝ≥0∞)*edist x y ≤ edist (blockEval (f v) word i x) (blockEval (f v) word i y)}
  refine ⟨W,inter_mem hT hbds,?_⟩
  intro Q hQ hW
  let zz (z : ∀ i, Q i) : T := ⟨fun i => z i, (hW (fun i _ => (z i).2)).1⟩
  have hbl (z : ∀ i, Q i) := (hW (fun i _ => (z i).2)).2 (zz z) rfl
  apply finite_synchronized_dimension Q hQ P.original G hr.le hr3 hβ hβ'
    (fun z => (zz z).2.1.recorded_contracts) (fun z => (zz z).2.2.2) word hinj hreset
    c hcp hc1 (fun z => hlow (zz z)) m hpos hle hbl u hu hZ _ (fun z => ((R _).compact_attractor (zz z).2.1).measurableSet)
  intro z x
  apply (R _).project_effective_mem (zz z).2.1
  refine ⟨flatten raw x,?_⟩
  rw [(zz z).2.2.1,← P.firstRecord_stream]
  exact hconcat x

end SmoothDimensionDrop.RecordedStage.Model

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory

/-- Choose one physical coefficient vector in any further nonempty open
subset of the region where the desired properties hold on almost every
point of every bounded parameter box. Apply this to a conjunction to meet
additional almost-everywhere requirements at the same parameter. -/
theorem exists_in_open_of_ae_boxes {E : Type*} [Fintype E] {W V : Set (E → ℝ)}
    {D : (E → ℝ) → Prop} (h : ∀ (Q : E → Set ℝ), (∀ i, Bornology.IsBounded (Q i)) →
      univ.pi Q ⊆ W → ∀ᵐ z ∂Measure.pi (fun i => sliceMeasure (Q i)), D (fun i => (z i : ℝ)))
    (hV : IsOpen V) (hVne : V.Nonempty) (hVW : V ⊆ W) : ∃ z ∈ V, D z := by
  obtain ⟨z₀,hz₀⟩ := hVne
  obtain ⟨δ,_hδ,hbox,hpos⟩ := positive_subbox z₀ (hV.mem_nhds hz₀)
  let Q := fun i => Ioo (z₀ i) (z₀ i+δ)
  have hQV : univ.pi Q ⊆ V := fun _ hz => hbox fun i hi => Ioo_subset_Icc_self (hz i hi)
  obtain ⟨z,hz⟩ := exists_parameter Q hpos (h Q (fun _ => Metric.isBounded_Ioo _ _) (hQV.trans hVW))
  exact ⟨fun i => z i,hQV (fun i _ => (z i).2),hz⟩

end SmoothDimensionDrop.BlockGeometry
