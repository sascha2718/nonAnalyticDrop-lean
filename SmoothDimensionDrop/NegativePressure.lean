module

public import SmoothDimensionDrop.StageDimension
public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.RecordedMarking

@[expose] public section

/-! # Persistence of a strictly negative recorded pressure -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Set Filter Topology MeasureTheory BlockGeometry RecordedPressure

variable {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]
variable (P : Model O C J)

/-- For a fixed word, the interval Lipschitz constant varies continuously
with a jointly continuous family of values and derivatives of the generators. -/
theorem continuous_wordLip {S Θ : Type*} [TopologicalSpace Θ] {α : ℝ}
    (f : Θ → S → ℝ → ℝ) (hf : ∀ z i, RegularBranch α (f z i))
    (hval : ∀ i, Continuous fun p : Θ × I => f p.1 i p.2)
    (hder : ∀ i, Continuous fun p : Θ × I => derivWithin (f p.1 i) I p.2)
    (w : List S) : Continuous fun z => intervalLip (wordMap (f z) w) := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let D : ContinuousMap (Θ × I) ℝ := ⟨_,(continuous_word_derivative f hf hval hder w).2⟩
  have H (z : Θ) : intervalLip (wordMap (f z) w) = ‖D.curry z‖ := by
    have hcz := IntervalGeometry.word_contDiffOn (hf z) w
    apply le_antisymm
    · apply Marker.intervalLip_le
      intro x hx y hy
      obtain ⟨v,hv,he⟩ := IntervalGeometry.secant hcz hx hy
      rw [he]
      exact mul_le_mul_of_nonneg_right ((D.curry z).norm_coe_le_norm (⟨v,hv⟩ : I)) (abs_nonneg _)
    · apply ((D.curry z).norm_le (lip_nonneg _)).mpr
      intro x; exact ConformalPressure.derivative_le_lip hcz x.2
  simp_rw [H]
  exact D.curry.continuous.norm

/-- Regularity of a finite family gives a single positive lower bound on its
absolute secant slopes, including orientation-reversing branches. -/
theorem lower_of_regular {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {α : ℝ}
    (hf : ∀ i, RegularBranch α (f i)) : ∃ a > 0, Lower f a := by
  obtain ⟨a,_,_,ha,_,_,_,_,hlo,_⟩ := IntervalGeometry.generator_bounds hf
  refine ⟨a,ha,?_⟩
  intro i x hx y hy
  obtain ⟨v,hv,he⟩ := IntervalGeometry.secant (hf i).2.1 hx hy
  exact he ▸ mul_le_mul_of_nonneg_right (hlo i v hv) (abs_nonneg _)

/-- A single partition sum below one forces strictly negative pressure for
the effective language of any valid regular stage. -/
theorem negative_of_partition_lt_one {t a b : ℝ} (h : P.Valid b)
    (ha : 0 < a) (hlo : Lower P.effective a) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (hZ : P.partition t n < 1) : FiniteStage.Negative P t := by
  obtain ⟨p,hp⟩ := P.has_pressure h ha hlo t ht
  have hpos := P.partition_pos h ha hlo t ht
  have hsub : Subadditive fun k => Real.log (P.partition t k) := by
    intro j k
    rw [← Real.log_mul (hpos j).ne' (hpos k).ne']
    apply Real.log_le_log (hpos _)
    apply part_add_le P.language P.language_shift
    · exact fun _ => Real.rpow_nonneg (lip_nonneg _) _
    · intro u v
      exact (Real.rpow_le_rpow (lip_nonneg _) (wordLip_mul h.recorded_contracts h.nonneg u v) ht).trans_eq
        (Real.mul_rpow (lip_nonneg _) (lip_nonneg _))
  have H : Real.log (P.partition t n)/(n : ℝ) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (hpos _) hZ) (Nat.cast_pos.mpr hn)
  have hN := hsub.eventually_div_lt_of_div_lt hn.ne' (show Real.log (P.partition t n)/(n:ℝ) < (Real.log (P.partition t n)/(n:ℝ))/2 by linarith)
  exact ⟨p, (le_of_tendsto hp (hN.mono fun _ hi => hi.le)).trans_lt (by linarith),hp⟩

/-- Negativity of the pressure at a frozen finite stage survives sufficiently
small changes of all of the coefficients, provided the recording is constant
there. -/
theorem negative_near {α β t : ℝ} (hF : ∀ i, RegularBranch α (P.original i))
    (hr : 0 < P.ratio) (hr1 : P.ratio < 1) (ht : 0 < t) (hN : FiniteStage.Negative P t)
    (hstable : ∀ᶠ z in 𝓝 P.translation,
      (P.withCoefficients z).Valid β ∧ (P.withCoefficients z).address = P.address) :
    ∀ᶠ z in 𝓝 P.translation, FiniteStage.Negative (P.withCoefficients z) t := by
  classical
  let R := P.withCoefficients
  let T := {z : J × C → ℝ | (R z).Valid β ∧ (R z).address = P.address}
  have hT : T ∈ 𝓝 P.translation := hstable
  let z₀ : T := ⟨_,mem_of_mem_nhds hT⟩
  let f (z : T) := (R z.1).effective
  have : Nonempty (Letter O (J × C)) := ⟨.reset⟩
  have hf (z : T) := P.moving_effective_regular hF hr hr1 z.1 z.2.1.recorded_contracts
  obtain ⟨a,ha,hl⟩ := lower_of_regular (hf z₀)
  obtain ⟨p,hp,hlim⟩ := hN
  have zlim : Tendsto (P.partition t) atTop (𝓝 0) := tendsto_zero_of_negative_pressure
    (P.partition_pos z₀.2.1 ha hl t ht.le) hlim hp
  obtain ⟨n,hn,hZn⟩ := ((eventually_gt_atTop 0).and (zlim.eventually_lt_const zero_lt_one)).exists
  let Z (z : T) := part P.language (fun w => intervalLip (wordMap (f z) w)^t) n
  have hZ : Continuous Z := by
    let d (w : List (Letter O (J × C))) := continuous_wordLip f hf
      (P.effective_value_continuous Subtype.val continuous_subtype_val (fun i => (hF i).2.1.continuousOn))
      (P.effective_derivative_continuous Subtype.val hF) w
    simp only [Z,part_eq_sum_prefixes]
    exact continuous_finsetSum _ fun i _ => (d _).rpow_const (fun _ => Or.inr ht.le)
  have eZ : ∀ᶠ z in 𝓝 z₀, Z z < 1 := hZ.continuousAt.eventually_lt continuousAt_const hZn
  rw [nhds_subtype,Filter.eventually_comap] at eZ
  filter_upwards [hT,eZ] with z hz hsmall
  let v : T := ⟨z,hz⟩
  have hLang : (R z).language = P.language := congrArg range hz.2
  obtain ⟨a',ha',hl'⟩ := lower_of_regular (hf v)
  exact (R z).negative_of_partition_lt_one hz.1 ha' hl' ht.le hn
    (by simpa only [partition,hLang] using (hsmall v rfl))

omit [Fintype O] in
/-- Compact containment of the moving branch images persists for any prescribed
open target. This applies in particular to the interior of the fixed gap. -/
theorem new_images_near (V : Set ℝ) (hV : IsOpen V) (hχ : ∀ j, Continuous (P.cutoff j))
    (hraw : ∀ c, MapsTo (P.raw (.tag c)) I V) (heff : ∀ e, MapsTo (P.effective (.tag e)) I V) :
    ∀ᶠ z in 𝓝 P.translation, (∀ c, MapsTo ((P.withCoefficients z).raw (.tag c)) I V) ∧
      ∀ e, MapsTo ((P.withCoefficients z).effective (.tag e)) I V := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnear (g : ((J × C → ℝ) × I) → ℝ) (hg : Continuous g)
      (hin : ∀ x : I, g (P.translation,x) ∈ V) :
      ∀ᶠ z in 𝓝 P.translation, ∀ x : I, g (z,x) ∈ V := by
    have hsub : ({P.translation} : Set (J × C → ℝ)) ×ˢ (univ : Set I) ⊆ g ⁻¹' V := by
      rintro ⟨z,x⟩ ⟨hz,_⟩; obtain rfl : z=P.translation := hz; exact hin x
    obtain ⟨U,V',hU,_,hz,hW,hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (hV.preimage hg) hsub
    filter_upwards [hU.mem_nhds (hz (mem_singleton _))] with z hzu x
    exact hUV ⟨hzu,hW (mem_univ x)⟩
  have h1 (c : C) := hnear (fun p => (P.withCoefficients p.1).raw (.tag c) p.2)
    (by unfold raw withCoefficients; fun_prop (disch := exact hχ _)) (fun x => hraw c x.2)
  have h2 (e : J × C) := hnear (fun p => (P.withCoefficients p.1).effective (.tag e) p.2)
    (by unfold effective branch withCoefficients; fun_prop) (fun x => heff e x.2)
  filter_upwards [Filter.eventually_all.mpr h1,Filter.eventually_all.mpr h2] with z hz hz'
  exact ⟨fun c x hx => hz c ⟨x,hx⟩,fun e x hx => hz' e ⟨x,hx⟩⟩

end SmoothDimensionDrop.RecordedStage.Model
