module

public import SmoothDimensionDrop.RecordedStage

@[expose] public section

/-! # Selecting a finite collection of physical marking pieces -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Set Filter Topology MeasureTheory BlockGeometry RecordedPressure
open scoped ENNReal NNReal

variable {O C J : Type*} [Fintype J]
variable (P : RecordedStage.Model O C J)

/-- Uniform lower bounds for all effective single letters on the ambient interval. -/
def Lower {A : Type*} (g : A → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ i, ∀ x ∈ I, ∀ y ∈ I, a*|x-y| ≤ |g i x-g i y|

theorem word_secant {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (v : List A) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap g v x-wordMap g v y| ≤ intervalLip (wordMap g v) * |x-y| := by
  by_cases he : x=y
  · simp [he]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mp
  unfold intervalLip
  refine le_csSup ⟨b^v.length,?_⟩ ⟨x,hx,y,hy,he,rfl⟩
  rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (word_bounds h hb v hx hy)

theorem wordLip_mul {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (u v : List A) : intervalLip (wordMap g (u++v)) ≤
      intervalLip (wordMap g u) * intervalLip (wordMap g v) := by
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,zero_ne_one,rfl⟩
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr
    rw [wordMap_append,Function.comp_apply,Function.comp_apply,mul_assoc]
    exact (word_secant h hb u (word_maps h v hx) (word_maps h v hy)).trans
      (mul_le_mul_of_nonneg_left (word_secant h hb v hx hy) (lip_nonneg _))

theorem wordWeight_low {A : Type*} {g : A → ℝ → ℝ} {b a q : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : Lower g a) (hq : 0 ≤ q) (w : List A) :
    (a^q)^w.length ≤ intervalLip (wordMap g w)^q := by
  rw [← Real.rpow_mul_natCast ha,mul_comm,Real.rpow_natCast_mul ha]
  exact Real.rpow_le_rpow (pow_nonneg ha _) (intervalLip_word_bounds h hb ha w (fun i _ => hl i)).1 hq

theorem has_pressure [Fintype O] [Fintype C] {b a : ℝ} (h : P.Valid b)
    (ha : 0 < a) (hl : Lower P.effective a) (q : ℝ) (hq : 0 ≤ q) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => Real.log (P.partition q n)/n) atTop (𝓝 p) := by
  let hX : P.language.Nonempty := ⟨_,⟨fun _ => .reset,rfl⟩⟩
  apply exists_pressure P.language hX (P.language_shift) _ _ (a^q)
    (Real.rpow_pos_of_pos ha _) (wordWeight_low h.recorded_contracts h.nonneg ha.le hl hq)
  intro u v
  exact (Real.rpow_le_rpow (lip_nonneg _) (wordLip_mul h.recorded_contracts h.nonneg u v) hq).trans_eq
    (Real.mul_rpow (lip_nonneg _) (lip_nonneg _))

theorem partition_pos [Fintype O] [Fintype C] {b a : ℝ} (h : P.Valid b)
    (ha : 0 < a) (hl : Lower P.effective a) (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    0 < P.partition q n := by
  let hX : P.language.Nonempty := ⟨_,⟨fun _ => .reset,rfl⟩⟩
  exact (pow_pos (Real.rpow_pos_of_pos ha _) _).trans_le (geometric_le_part P.language hX _
    (a^q) (Real.rpow_pos_of_pos ha _) (wordWeight_low h.recorded_contracts h.nonneg ha.le hl hq) n)

theorem partition_exponent [Fintype O] [Fintype C] {a b u t : ℝ} (h : P.Valid b)
    (hb : 0 < b) (ha : 0 < a) (hl : Lower P.effective a) (hut : u < t) (n : ℕ) :
    P.partition t n ≤ P.partition u n * Real.exp (-(n:ℝ)*((t-u) * (-Real.log b))) := by
  classical
  unfold partition
  rw [part_eq_sum_prefixes,part_eq_sum_prefixes,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  let f := intervalLip (wordMap P.effective (List.ofFn w))
  have hd := intervalLip_word_bounds h.recorded_contracts h.nonneg ha.le (List.ofFn w) (fun i _ => hl i)
  have hf : 0 < f := (pow_pos ha _).trans_le hd.1
  have hf' : f ≤ b^n := by simpa [f] using hd.2
  change f^t ≤ f^u * _
  rw [show t = u+(t-u) by ring,Real.rpow_add hf]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hf.le _)
  refine (Real.rpow_le_rpow hf.le hf' (sub_nonneg.mpr hut.le)).trans_eq ?_
  rw [Real.rpow_def_of_pos (pow_pos hb _),Real.log_pow]
  congr 1
  ring

/-- Each new gate adds one distinguished tag; existing tags retain their identity. -/
abbrev Gates (J : Type*) : ℕ → Type _ | 0 => J | n+1 => Option (Gates J n)

instance gatesFintype (J : Type*) [Fintype J] (n : ℕ) : Fintype (Gates J n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype J)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Option (Gates J n)))

noncomputable def openMany (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) :
    (n : ℕ) → RecordedStage.Model O C (Gates J n)
  := Nat.rec P (fun n Q => Q.openOne (W n) (χ n))

theorem openMany_raw (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).raw = P.raw := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((P.openMany W χ n).openOne (W n) (χ n)).raw = _
    rw [openOne_raw,ih]

theorem openMany_attractor (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).attractor = P.attractor := by
  unfold attractor
  rw [openMany_raw]

omit [Fintype J] in
theorem openOne_mark_none (W : Set ℝ) (χ : ℝ → ℝ) (x : ℝ) :
    (P.openOne W χ).mark x = none ↔ P.mark x = none ∧ x ∉ W := by
  classical
  cases hm : P.mark x <;> simp [openOne,hm]

omit [Fintype J] in
theorem openMany_mark (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (P.openMany W χ n).mark x = none ↔ P.mark x = none ∧ ∀ i < n, x ∉ W i := by
  classical
  induction n with
  | zero =>
    change P.mark x = none ↔ _
    simp
  | succ n ih =>
    exact ((P.openMany W χ n).openOne_mark_none (W n) (χ n) x).trans (by
      rw [ih,Nat.forall_lt_succ_right,and_assoc])

theorem openMany_valid (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) {b : ℝ} (h : P.Valid b)
    (hdis : ∀ i j, i ≠ j → ∀ x ∈ P.attractor, x ∈ W i → x ∉ W j)
    (hinact : ∀ i, ∀ x ∈ P.attractor, x ∈ W i → P.mark x = none)
    (hχ : ∀ i, ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W i ↔ x ∈ W i) ∧
      χ i y = (W i).indicator 1 x) (n : ℕ) : (P.openMany W χ n).Valid b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply valid_openOne _ _ _ ih
    · rw [openMany_attractor]
      intro x hx hxw
      exact (P.openMany_mark W χ n x).mpr ⟨hinact n x hx hxw,fun i hi => hdis n i (by omega) x hx hxw⟩
    · rw [openMany_attractor]; exact hχ n

omit [Fintype J] in
theorem openMany_lower (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) {a : ℝ}
    (hl : Lower P.effective a) (n : ℕ) : Lower (P.openMany W χ n).effective a := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    intro i
    change ∀ x ∈ I, ∀ y ∈ I, a*|x-y| ≤ |((P.openMany W χ n).openOne (W n) (χ n)).effective i x-
      ((P.openMany W χ n).openOne (W n) (χ n)).effective i y|
    rw [openOne_effective]
    exact ih (erase i)

omit [Fintype J] in
theorem openMany_ratio_original (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).ratio = P.ratio ∧ (P.openMany W χ n).original = P.original := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih

/-- Frozen models have the same stationary measure, after identifying the two
copies of the physical attractor. We count with that single fixed measure. -/
theorem frozen_uniform_bound {J' : Type*} [Fintype J'] [Fintype O] [Fintype C]
    (Q : RecordedStage.Model O C J') {b : ℝ} (h : P.Valid b) (hQ : Q.Valid b)
    (hraw : Q.raw = P.raw) (i₀ : O) (hr : 0 ≤ Q.ratio)
    (hF : ∀ x ∈ I, ∀ y ∈ I, Q.ratio*|x-y| ≤ |Q.original i₀ x-Q.original i₀ y|)
    (μ : Measure P.attractor) [IsProbabilityMeasure μ]
    (hs : μ = ∑ i, (Fintype.card (Letter Unit C) : ℝ≥0∞)⁻¹ • μ.map (P.subbranch h i₀ i))
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (Fintype.card (Letter Unit C) : ℝ)^n * (Q.ratio^q)^n ≤
      2 * ((1 + Fintype.card C : ℕ):ℝ)^(2*((n:ℝ)*μ.real {x : P.attractor | Q.mark x = none})) *
        Q.partition q n := by
  have hK : P.attractor = Q.attractor := by unfold attractor; rw [hraw]
  let e : P.attractor → Q.attractor := fun x => ⟨x.1,hK ▸ x.2⟩
  have he : Measurable e := continuous_subtype_val.subtype_mk (fun x => hK ▸ x.2) |>.measurable
  let m := (Fintype.card (Letter Unit C) : ℝ≥0∞)⁻¹
  have hstat : μ.map e = ∑ i, m • (μ.map e).map (Q.subbranch hQ i₀ i) := by
    calc
      _ = (∑ i, m • μ.map (P.subbranch h i₀ i)).map e := congrArg (Measure.map e) hs
      _ = ∑ i, m • (μ.map e).map (Q.subbranch hQ i₀ i) := by
        rw [Measure.map_finset_sum' he.aemeasurable]
        apply Finset.sum_congr rfl
        intro i _
        rw [Measure.map_smul _ he.aemeasurable,Measure.map_map he (P.subbranch_lipschitz h i₀ i).continuous.measurable,
          Measure.map_map (Q.subbranch_lipschitz hQ i₀ i).continuous.measurable he]
        congr 2
        funext x
        apply Subtype.ext
        exact congrFun (congrFun hraw (subletter i₀ i)) x |>.symm
  have H := Q.actual_uniform_bound hQ i₀ hr hF (μ.map e) hstat q hq n
  have hpre : e ⁻¹' {x : Q.attractor | Q.mark x = none} = {x : P.attractor | Q.mark x = none} := rfl
  simpa only [measureReal_def,Measure.map_apply he (Q.measurable_unmarked hQ),hpre] using H

/-- A clopen subset of a compact physical set realised by an ambient smooth
plateau. Every point of the complement has an open margin from its support. -/
theorem ambient_plateau {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) (U : Set K) (hU : IsClopen U) :
    ∃ (W : Set ℝ) (χ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ range χ ⊆ Icc 0 1 ∧
      IsOpen W ∧ (∀ x : K, (x:ℝ) ∈ W ↔ x ∈ U) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, (y ∈ W ↔ x ∈ W) ∧ χ y = W.indicator 1 x) ∧
      IsCompact (K ∩ W) ∧ IsCompact (K \ W) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := (Subtype.val : K → ℝ) '' U
  let B := (Subtype.val : K → ℝ) '' Uᶜ
  have ha : IsCompact A := hU.isClosed.isCompact.image continuous_subtype_val
  have hb : IsCompact B := hU.compl.isClosed.isCompact.image continuous_subtype_val
  have hsub : A ⊆ Bᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact hy ((Subtype.ext hyx : y=x) ▸ hx)
  have hAI : A ⊆ Ioo (-1) 2 := by
    rintro _ ⟨x,_,rfl⟩
    obtain ⟨hx,hy⟩ := hKI x.2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨χ,W,hs,hr,hw,haW,hχ,hcb⟩ := exists_smooth_plateau_inside A (Bᶜ ∩ Ioo (-1) 2)
    ha.isClosed (hb.isClosed.isOpen_compl.inter isOpen_Ioo) (subset_inter hsub hAI)
  have hc : closure (Function.support χ) ⊆ Bᶜ := hcb.trans inter_subset_left
  have hcomp : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-1:ℝ) 2) isCompact_Icc
    (subset_closure.trans (hcb.trans (inter_subset_right.trans Ioo_subset_Icc_self)))
  have hWs : W ⊆ Function.support χ := fun x hx => by
    change χ x ≠ 0
    rw [hχ x hx]; norm_num
  have hi (x : K) : (x:ℝ) ∈ W ↔ x ∈ U := by
    refine ⟨fun hx => ?_,fun hx => haW ⟨x,hx,rfl⟩⟩
    by_contra hu
    exact hc (subset_closure (hWs hx)) ⟨x,hu,rfl⟩
  refine ⟨W,χ,hs,hcomp,hr,hw,hi,?_,?_,?_⟩
  · intro x hx
    by_cases hxw : x ∈ W
    · filter_upwards [hw.mem_nhds hxw] with y hy
      simp [hy,hxw,hχ y hy]
    · have hxb : x ∈ B := ⟨⟨x,hx⟩,fun he => hxw ((hi _).mpr he),rfl⟩
      have hout : x ∉ closure (Function.support χ) := fun h => hc h hxb
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with y hy
      have hm : y ∉ Function.support χ := fun hh => hy (subset_closure hh)
      simp [hxw,show y ∉ W from fun h => hm (hWs h),Function.notMem_support.mp hm]
  · convert ha using 1
    ext x
    constructor
    · rintro ⟨hx,hw⟩
      exact ⟨⟨x,hx⟩,(hi _).mp hw,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,(hi y).mpr hy⟩
  · convert hb using 1
    ext x
    constructor
    · rintro ⟨hx,hw⟩
      exact ⟨⟨x,hx⟩,fun h => hw ((hi _).mpr h),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,fun hw => hy ((hi y).mp hw)⟩

open Classical in
/-- All nonempty full words shorter than the return threshold. -/
noncomputable def shortWords (A : Type*) [Fintype A] (L : ℕ) : Finset (List A) :=
  (Finset.Ico 1 L).biUnion fun n => Finset.univ.image (@List.ofFn A n)

theorem mem_shortWords {A : Type*} [Fintype A] (L : ℕ) (v : List A) :
    v ∈ shortWords A L ↔ 0 < v.length ∧ v.length < L := by
  classical
  constructor
  · rintro h
    obtain ⟨n,hn,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
    simpa using (show 0<n ∧ n<L from ⟨ha,hb⟩)
  · rintro ⟨hpos,hlt⟩
    exact Finset.mem_biUnion.mpr ⟨v.length,Finset.mem_Ico.mpr ⟨hpos,hlt⟩,
      Finset.mem_image.mpr ⟨v.get,Finset.mem_univ _,List.ofFn_get _⟩⟩

theorem word_mem {b : ℝ} (h : P.Valid b) (v : List (Letter O C)) {x : ℝ} (hx : x ∈ P.attractor) :
    wordMap P.raw v x ∈ P.attractor := by
  induction v with
  | nil => exact hx
  | cons i v ih => exact P.raw_mem h i ih

noncomputable def physicalWord {b : ℝ} (h : P.Valid b) (v : List (Letter O C))
    (x : P.attractor) : P.attractor := ⟨wordMap P.raw v x,P.word_mem h v x.2⟩

theorem physicalWord_lipschitz [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b)
    (v : List (Letter O C)) :
    LipschitzWith ⟨b^v.length,pow_nonneg h.nonneg _⟩ (P.physicalWord h v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact word_bounds h.full_contracts h.nonneg _ ((P.isAttractor h).subset_I x.2) ((P.isAttractor h).subset_I y.2)

theorem open_unmarked {b : ℝ} (h : P.Valid b) :
    IsOpen {x : P.attractor | P.mark x = none} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [continuous_subtype_val.continuousAt.eventually (h.flat (x:ℝ) x.2)] with y hy
  exact hy.1.trans hx

/-- The collection used to search for the finite stopping index. Its members are
ambient open neighborhoods of the individual compact clopen subsets of the attractor. -/
structure PatchFamily [Fintype O] [Fintype C] (L : ℕ) where
  W : ℕ → Set ℝ
  χ : ℕ → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ i)
  compact : ∀ i, HasCompactSupport (χ i)
  bounds : ∀ i, range (χ i) ⊆ Icc 0 1
  disjoint_on : ∀ i j, i ≠ j → ∀ x ∈ P.attractor, x ∈ W i → x ∉ W j
  inactive : ∀ i, ∀ x ∈ P.attractor, x ∈ W i → P.mark x = none
  flat : ∀ i, ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W i ↔ x ∈ W i) ∧ χ i y = (W i).indicator 1 x
  on : ∀ i, IsCompact (P.attractor ∩ W i)
  off : ∀ i, IsCompact (P.attractor \ W i)
  no_return : ∀ i (v : List (Letter O C)), 0 < v.length → v.length < L →
    ∀ x ∈ P.attractor, x ∈ W i → wordMap P.raw v x ∉ W i

theorem find_patches [Fintype O] [Fintype C] [TotallyDisconnectedSpace P.attractor]
    {b : ℝ} (h : P.Valid b) (L : ℕ) (x₀ : P.attractor)
    (hx : P.mark x₀ = none → ∀ v ∈ shortWords (Letter O C) L, wordMap P.raw v x₀ ≠ x₀)
    (μ : Measure P.attractor) [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} = 0) :
    ∃ d : P.PatchFamily L, (P.mark x₀ = none → (x₀:ℝ) ∈ d.W 0) ∧
      Tendsto (fun j : ℕ => μ.real {x : P.attractor | (P.openMany d.W d.χ j).mark x = none})
        atTop (𝓝 0) := by
  classical
  let : CompactSpace P.attractor := isCompact_iff_compactSpace.mp (P.compact_attractor h)
  let S := shortWords (Letter O C) L
  let g := P.physicalWord h
  let U := {x : P.attractor | P.mark x = none}
  have hcont (i) (_ : i ∈ S) : Continuous (g i) := (P.physicalWord_lipschitz h i).continuous
  have hex : ∃ V : ℕ → Set P.attractor, (x₀ ∈ U → x₀ ∈ V 0) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, IsClopen (V i) ∧ V i ⊆ U ∧ ∀ v ∈ S, Disjoint (g v '' V i) (V i)) ∧
      {x ∈ U | ∀ v ∈ S, g v x ≠ x} ⊆ ⋃ i, V i := by
    by_cases hx₀ : x₀ ∈ U
    · obtain ⟨V,hm,hd,hV,hc⟩ := exists_return_cover_through S g U (P.open_unmarked h) x₀ hx₀
        (fun v hv he => hx hx₀ v hv (congrArg Subtype.val he)) hcont
      exact ⟨V,fun _ => hm,hd,hV,hc⟩
    · obtain ⟨V,hd,hV,hc⟩ := exists_disjoint_return_cover S g U (P.open_unmarked h) hcont
      exact ⟨V,fun h => False.elim (hx₀ h),hd,hV,hc⟩
  obtain ⟨V,hxV,hd,hV,hcover⟩ := hex
  choose W χ hs hc hbounds hW he hflat hon hoff using fun i =>
    ambient_plateau (P.compact_attractor h) (P.isAttractor h).subset_I (V i) (hV i).1
  let d : P.PatchFamily L := {
    W := W, χ := χ, smooth := hs, compact := hc, bounds := hbounds, flat := hflat, on := hon, off := hoff
    inactive := fun i x hx hw => (hV i).2.1 ((he i ⟨x,hx⟩).mp hw)
    disjoint_on := fun i j hij x hx hi hj =>
      Set.disjoint_left.mp (hd hij) ((he i ⟨x,hx⟩).mp hi) ((he j ⟨x,hx⟩).mp hj)
    no_return := fun i v hv hvL x hx hi hvx => Set.disjoint_left.mp
      ((hV i).2.2 v ((mem_shortWords L v).mpr ⟨hv,hvL⟩))
      ⟨⟨x,hx⟩,(he i ⟨x,hx⟩).mp hi,rfl⟩ ((he i (g v ⟨x,hx⟩)).mp hvx) }
  refine ⟨d,fun hx => (he 0 x₀).mpr (hxV hx),?_⟩
  have hcontract (v) (hv : v ∈ S) : ∃ b : ℝ≥0, (b:ℝ)<1 ∧ LipschitzWith b (g v) :=
    ⟨⟨b^v.length,pow_nonneg h.nonneg _⟩,
      pow_lt_one₀ h.nonneg h.lt_one ((mem_shortWords L v).mp hv).1.ne',P.physicalWord_lipschitz h v⟩
  have H := RecordedDynamics.remaining_mass_tendsto_zero μ hμ S g hcontract U
    (P.measurable_unmarked h) V (fun i => (hV i).1.isOpen.measurableSet) hcover
  refine H.congr fun j => congrArg μ.real ?_
  ext x
  change (_ ∧ ¬ _) ↔ (P.openMany W χ j).mark x = none
  rw [openMany_mark]
  simp only [Set.mem_iUnion,not_exists]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => (he i x).not.symm

omit [Fintype J] in
theorem openMany_offset (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (n : ℕ) :
    (P.openMany W χ n).offset = P.offset := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

omit [Fintype J] in
theorem openMany_cutoffs (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (H : (ℝ → ℝ) → Prop)
    (hP : ∀ j, H (P.cutoff j)) (hχ : ∀ j, H (χ j)) (n : ℕ) :
    ∀ j, H ((P.openMany W χ n).cutoff j) := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    intro j
    cases j with
    | none => exact hχ n
    | some i => exact ih i

omit [Fintype J] in
theorem openMany_affine (W : ℕ → Set ℝ) (χ : ℕ → ℝ → ℝ) (H : (ℝ → ℝ) → Prop)
    (hD : H (P.effective .reset)) (hP : ∀ e, H (P.effective (.tag e))) (n : ℕ) :
    ∀ e, H ((P.openMany W χ n).effective (.tag e)) := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rintro ⟨_|j,c⟩
    · change H (((P.openMany W χ n).openOne (W n) (χ n)).effective (.tag (none,c)))
      rw [openOne_effective]
      change H (fun x => (P.openMany W χ n).ratio*x+(P.openMany W χ n).offset)
      rw [(P.openMany_ratio_original W χ n).1,P.openMany_offset]
      exact hD
    · change H (((P.openMany W χ n).openOne (W n) (χ n)).effective (.tag (some j,c)))
      rw [openOne_effective]
      exact ih (j,c)

/-- Select finitely many smooth physical cutoffs, keeping their amplitudes zero,
with opposite signs of the recorded pressures at the prescribed exponents. The
point for separating a pair of words is chosen after fixing the return length. -/
theorem choose_supports [Fintype O] [Fintype C] [TotallyDisconnectedSpace P.attractor]
    {a b u t p₀ : ℝ} (h : P.Valid b) (hb : 0 < b)
    (ha : 0 < a) (hl : Lower P.effective a) (hu : 0 ≤ u) (hut : u < t)
    (hp₀ : Tendsto (fun n : ℕ => Real.log (P.partition t n)/n) atTop (𝓝 p₀))
    (i₀ : O) (hr : 0 < P.ratio)
    (hF : ∀ x ∈ I, ∀ y ∈ I, P.ratio*|x-y| ≤ |P.original i₀ x-P.original i₀ y|)
    (hi : ∀ i, Function.Injective (P.subbranch h i₀ i)) (hf : ¬∃ x, ∀ i, P.subbranch h i₀ i x=x)
    (hfull : 0 < Real.log ((Fintype.card (Letter Unit C):ℝ)*P.ratio^t))
    (L : ℕ) (hL : 0<L) (hstart : p₀ + Real.log ((1 + Fintype.card C : ℕ):ℝ) / L < 0)
    (hgap : Real.log ((1 + Fintype.card C : ℕ):ℝ) / L < (t-u)*(-Real.log b))
    (x₀ : P.attractor)
    (hx : P.mark x₀ = none → ∀ v ∈ shortWords (Letter O C) L, wordMap P.raw v x₀ ≠ x₀) :
    ∃ (d : P.PatchFamily L) (j : ℕ), 1 ≤ j ∧ (P.openMany d.W d.χ j).Valid b ∧
      (P.openMany d.W d.χ j).mark x₀ ≠ none ∧ ∃ p q : ℝ, p < 0 ∧ 0 < q ∧
      Tendsto (fun n : ℕ => Real.log ((P.openMany d.W d.χ j).partition t n)/n) atTop (𝓝 p) ∧
      Tendsto (fun n : ℕ => Real.log ((P.openMany d.W d.χ j).partition u n)/n) atTop (𝓝 q) := by
  classical
  let : Nonempty (Letter Unit C) := ⟨.reset⟩
  obtain ⟨μ,hprob,hμ,hstat⟩ := P.stationary_subbranches h i₀ hi hf
  let : IsProbabilityMeasure μ := hprob
  obtain ⟨d,hdx,hdμ⟩ := P.find_patches h L x₀ hx μ hμ
  let Q := P.openMany d.W d.χ
  have hv j : (Q j).Valid b := P.openMany_valid d.W d.χ h d.disjoint_on d.inactive d.flat j
  have hlo j : Lower (Q j).effective a := P.openMany_lower d.W d.χ hl j
  have ht := hu.trans hut.le
  choose p hp using fun j => (Q j).has_pressure (hv j) ha (hlo j) t ht
  choose q hq using fun j => (Q j).has_pressure (hv j) ha (hlo j) u hu
  have hp0 : p 0 = p₀ := tendsto_nhds_unique (hp 0) hp₀
  have hinc (j : ℕ) : ∃ k : ℕ, ∀ n : ℕ, (Q (j+1)).partition t n ≤
      ((1 + Fintype.card C : ℕ):ℝ)^(1+n/L+k)*(Q j).partition t n := by
    have he : (Q j).attractor = P.attractor := P.openMany_attractor d.W d.χ j
    have he' : (Q j).raw = P.raw := P.openMany_raw d.W d.χ j
    obtain ⟨k,hk⟩ := (Q j).one_piece_partition (hv j) (d.W j) (d.χ j)
      (he ▸ d.on j) (he ▸ d.off j) L hL (by rw [he,he']; exact d.no_return j)
    exact ⟨k,hk t⟩
  choose k hk using hinc
  let mass j := μ.real {x : P.attractor | (Q j).mark x = none}
  have hcount (j n : ℕ) : (Fintype.card (Letter Unit C):ℝ)^n*(P.ratio^t)^n ≤
      2*((1 + Fintype.card C : ℕ):ℝ)^(2*(n:ℝ)*mass j)*(Q j).partition t n := by
    obtain ⟨hrj,hfj⟩ := P.openMany_ratio_original d.W d.χ j
    have H := P.frozen_uniform_bound (Q j) h (hv j) (P.openMany_raw d.W d.χ j) i₀
      (hrj ▸ hr.le) (by rw [hrj,hfj]; exact hF) μ hstat t ht n
    rw [← mul_assoc] at H
    exact hrj ▸ H
  obtain ⟨j,hj,_,hn,hpos⟩ := exists_finite_marking k hL
    (show (1:ℝ) ≤ (1 + Fintype.card C : ℕ) by exact_mod_cast Nat.le_add_right 1 _)
    (show 0 < (Fintype.card (Letter Unit C):ℝ) by exact_mod_cast Fintype.card_pos)
    hr (fun j => (Q j).partition_pos (hv j) ha (hlo j) t ht)
    (fun j => (Q j).partition_pos (hv j) ha (hlo j) u hu) hp hq hk hcount
    (fun j => (Q j).partition_exponent (hv j) hb ha (hlo j) hut) hdμ hfull (hp0 ▸ hstart) hgap
  refine ⟨d,j,hj,hv j,?_,p j,q j,hn,hpos,hp j,hq j⟩
  intro hmark
  have hm := (P.openMany_mark d.W d.χ j x₀).mp hmark
  exact hm.2 0 hj (hdx hm.1)

end SmoothDimensionDrop.RecordedStage.Model
