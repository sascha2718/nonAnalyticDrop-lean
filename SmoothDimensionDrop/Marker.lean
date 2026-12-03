module

public import SmoothDimensionDrop.CoordinateTransport
public import SmoothDimensionDrop.ExtensionGeometry
public import SmoothDimensionDrop.OpenSetPressure
public import SmoothDimensionDrop.RecordedStage
public import Mathlib.Topology.MetricSpace.Perfect

@[expose] public section

/-! The unchanged affine marker and the initial stage with no active cutoffs. -/

namespace SmoothDimensionDrop.Marker

open Set Filter Topology Metric
open scoped ENNReal
open BlockGeometry RecordedStage

private theorem zero_I : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
private theorem one_I : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

/-- A nontrivial compact regular interval attractor has no isolated point. -/
theorem perfect_attractor {O : Type*} [Fintype O] [Nonempty O] {F : O → ℝ → ℝ}
    {α : ℝ} (hF : ∀ i,RegularBranch α (F i)) {K : Set ℝ} (hK : IsAttractor F K)
    (hN : K.Nontrivial) : Perfect K := by
  obtain ⟨a,b,_,ha,hb,hb1,_,hLip,hlow,_⟩ := IntervalGeometry.generator_bounds hF
  have hinj (i : O) : InjOn (F i) I := by
    intro x hx y hy he
    obtain ⟨z,hz,H⟩ := IntervalGeometry.secant (hF i).2.1 hx hy
    rw [he,sub_self,abs_zero] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (ha.trans_le (hlow i z hz)).ne'))
  have hword (w : List O) : InjOn (wordMap F w) I := by
    induction w with
    | nil => exact injOn_id I
    | cons i w ih => exact (hinj i).comp ih (IntervalGeometry.word_mapsTo hF w)
  refine ⟨hK.isCompact.isClosed,preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr hb1
  obtain ⟨w,hw,y,hy,he⟩ := hK.exists_word n hx
  obtain ⟨z,hz,hzy⟩ := hN.exists_ne y
  have hd := IntervalGeometry.word_distance hF hb hLip w (hK.subset_I hz) (hK.subset_I hy)
  have hzy' : |z-y| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [(hK.subset_I hz).2,(hK.subset_I hy).1],by linarith [(hK.subset_I hz).1,(hK.subset_I hy).2]⟩
  rw [hw,he] at hd
  refine ⟨wordMap F w z,⟨hrU ?_,hK.wordMap_mem w hz⟩,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq]
    exact hd.trans_lt (((mul_le_mul_of_nonneg_left hzy' (pow_nonneg hb n)).trans_eq (mul_one _)).trans_lt hn)
  · exact fun heq => hzy (hword w (hK.subset_I hz) (hK.subset_I hy) (heq.trans he.symm))

theorem uncountable_attractor {O : Type*} [Fintype O] [Nonempty O] {F : O → ℝ → ℝ}
    {α : ℝ} (hF : ∀ i,RegularBranch α (F i)) {K : Set ℝ} (hK : IsAttractor F K)
    (hN : K.Nontrivial) : ¬ K.Countable := by
  obtain ⟨g,hg,_,hi⟩ := (perfect_attractor hF hK hN).exists_nat_bool_injection hK.nonempty
  intro hcount
  have h : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff,← Cardinal.power_def,Cardinal.mk_bool,Cardinal.mk_nat,Cardinal.two_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  apply not_countable_univ_iff.mpr h (countable_of_injective_of_countable_image hi.injOn ?_)
  rw [image_univ]
  exact hcount.mono hg

def initial {O C : Type*} (f : O → ℝ → ℝ) (r d : ℝ) : Model O C (Fin 0) where
  original := f
  ratio := r
  offset := d
  cutoff := Fin.elim0
  translation := fun p => p.1.elim0
  mark := fun _ => none

theorem affine_regular {α r d : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) : RegularBranch α (fun x : ℝ => r*x+d) := by
  have hder {x : ℝ} (hx : x ∈ I) : derivWithin (fun z : ℝ => r*z+d) I x = r := by
    simpa using (((hasDerivAt_id x).const_mul r).add_const d).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) x hx)
  have hb : CoordinateTransport.DerivativeBounds α (fun x : ℝ => r*x+d) r 0 :=
    ⟨by fun_prop,hr.le,le_rfl,fun x hx => by rw [hder hx,abs_of_pos hr],
      fun x hx y hy => by simp [hder hx,hder hy]⟩
  exact hb.regular hm (fun _ hx => by rw [hder hx]; exact hr.ne') hr1

theorem effective_regular {O C : Type*} (f : O → ℝ → ℝ) {α r d : ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) :
    ∀ i, RegularBranch α ((initial (C := C) f r d).effective i) := by
  rintro (i|_|⟨i,c⟩)
  · exact hf i
  · exact affine_regular hr hr1 hm
  · exact i.elim0

theorem initial_valid {O C : Type*} {f : O → ℝ → ℝ} {r d b : ℝ}
    (hb : 0 ≤ b) (hb1 : b < 1) (hF : Contracts f b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) : (initial (C := C) f r d).Valid b := by
  have hd (x y : ℝ) : |(r*x+d)-(r*y+d)| ≤ b*|x-y| := by
    rw [show r*x+d-(r*y+d) = r*(x-y) by ring,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hrb (abs_nonneg _)
  have hf : Contracts (initial (C := C) f r d).raw b := by
    constructor
    · rintro (i|_|c)
      · exact hF.maps _
      · exact hm
      · intro x hx; simpa [Model.raw,initial] using hm hx
    · rintro (i|_|c) x hx y hy
      · exact hF.bound _ _ hx _ hy
      · exact hd x y
      · simpa [Model.raw,initial] using hd x y
  have he : Contracts (initial (C := C) f r d).effective b := by
    constructor
    · rintro (i|_|⟨j,c⟩)
      · exact hF.maps _
      · exact hm
      · exact j.elim0
    · rintro (i|_|⟨j,c⟩) x hx y hy
      · exact hF.bound _ _ hx _ hy
      · exact hd x y
      · exact j.elim0
  exact ⟨hb,hb1,hf,he,fun _ _ => .of_forall (fun _ => ⟨rfl,fun j => j.elim0⟩)⟩

theorem initial_language {O C : Type*} (f : O → ℝ → ℝ) (r d : ℝ) :
    (initial (C := C) f r d).language = univ := by
  let lift : Letter O (Fin 0 × C) → Letter O C
    | .old i => .old i
    | .reset => .reset
    | .tag p => p.1.elim0
  apply Set.eq_univ_of_forall
  intro ω
  refine ⟨fun n => lift (ω n),funext fun n => ?_⟩
  change (initial (C := C) f r d).label _ (lift (ω n)) = ω n
  cases ω n with
  | old i => rfl
  | reset => rfl
  | tag p => exact p.1.elim0

private def coarseEquiv (O C : Type*) : Letter O (Fin 0 × C) ≃ Option O where
  toFun
    | .old i => some i
    | .reset => none
    | .tag p => p.1.elim0
  invFun
    | some i => .old i
    | none => .reset
  left_inv v := by cases v with | old i => rfl | reset => rfl | tag p => exact p.1.elim0
  right_inv v := by cases v <;> rfl

theorem intervalLip_le {g : ℝ → ℝ} {b : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x-g y| ≤ b*|x-y|) : intervalLip g ≤ b := by
  apply csSup_le
  · exact ⟨_,0,zero_I,1,one_I,zero_ne_one,rfl⟩
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h _ hx _ hy)

theorem word_lip_of_reset {O C : Type*} {f : O → ℝ → ℝ} {α r d : ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) {w : List (Letter O (Fin 0 × C))}
    (hw : .reset ∈ w) : intervalLip (wordMap (initial f r d).effective w) ≤ r := by
  let P := initial (C := C) f r d
  let G := P.effective
  have hG := effective_regular (C := C) f hf hr hr1 hm
  have hdist (u : List (Letter O (Fin 0 × C))) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      |wordMap G u x-wordMap G u y| ≤ |x-y| := by
    simpa using IntervalGeometry.word_distance hG zero_le_one (fun i => (hG i).2.2.2.1.le) u hx hy
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hw
  apply intervalLip_le
  intro x hx y hy
  have hxv := IntervalGeometry.word_mapsTo hG v hx
  have hyv := IntervalGeometry.word_mapsTo hG v hy
  rw [wordMap_append]
  calc
    _ ≤ |(r*wordMap G v x+d)-(r*wordMap G v y+d)| := hdist u (hm hxv) (hm hyv)
    _ = r*|wordMap G v x-wordMap G v y| := by rw [show r*wordMap G v x+d-(r*wordMap G v y+d)
      = r*(wordMap G v x-wordMap G v y) by ring,abs_mul,abs_of_pos hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdist v hx hy) hr.le

/-- At a fixed length, the extra weight costs at most the alphabet size to that
power times the weight of one reset. This is independent of the number of copies. -/
theorem coarse_partition_le {O C : Type*} [Fintype O] [Fintype C] [Nonempty O] {f : O → ℝ → ℝ}
    {α r d t : ℝ} (hf : ∀ i,RegularBranch α (f i)) (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) (ht : 0 < t) (n : ℕ) :
    (∑ w : Fin n → Letter O (Fin 0 × C), intervalLip (wordMap (initial f r d).effective (List.ofFn w))^t)
      ≤ (∑ w : Fin n → O, intervalLip (wordMap f (List.ofFn w))^t) + ((Fintype.card O : ℝ)+1)^n*r^t := by
  classical
  let E := Letter O (Fin 0 × C)
  let G := (initial (C := C) f r d).effective
  let lift : (Fin n → O) ↪ (Fin n → E) := ⟨fun w i => .old (w i),fun a b H => funext fun i => by
    have h : Letter.old (E := Fin 0 × C) (a i) = .old (b i) := congrFun H i
    exact Letter.old.inj h⟩
  let olds := Finset.univ.map lift
  let W (w : Fin n → E) := intervalLip (wordMap G (List.ofFn w))^t
  have hweight (w : Fin n → O) : W (lift w) = intervalLip (wordMap f (List.ofFn w)) ^ t := by
    have hword (v : List O) : wordMap G (v.map (Letter.old (E := Fin 0 × C))) = wordMap f v := by
      induction v with
      | nil => rfl
      | cons i v ih => simp only [List.map_cons,wordMap_cons,ih]; rfl
    change intervalLip (wordMap G (List.ofFn ((Letter.old (E := Fin 0 × C)) ∘ w))) ^ t = _
    rw [← List.map_ofFn,hword]
  have hrest (w : Fin n → E) (hw : w ∉ olds) : W w ≤ r^t := by
    have hreset : Letter.reset ∈ List.ofFn w := by
      by_contra h
      have hne (i : Fin n) : w i ≠ .reset := fun hi => h (List.mem_ofFn.mpr ⟨i,hi⟩)
      let old (i : Fin n) := ((coarseEquiv O C) (w i)).getD (Classical.arbitrary O)
      apply hw
      refine Finset.mem_map.mpr ⟨old,Finset.mem_univ _,funext fun i => ?_⟩
      change Letter.old (((coarseEquiv O C) (w i)).getD _) = w i
      cases he : w i with
      | old j => rfl
      | reset => exact (hne i he).elim
      | tag p => exact p.1.elim0
    have hpos : 0 ≤ intervalLip (wordMap G (List.ofFn w)) := by
      have h := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn (effective_regular (C := C) f hf hr hr1 hm) (List.ofFn w)) zero_I one_I
      simp at h
      exact (abs_nonneg _).trans h
    exact Real.rpow_le_rpow hpos (word_lip_of_reset hf hr hr1 hm hreset) ht.le
  have hcard : Fintype.card E = Fintype.card O + 1 := by
    simpa [E] using Fintype.card_congr (coarseEquiv O C)
  calc
    _ ≤ ∑ w : Fin n → E, ((if w ∈ olds then W w else 0) + r^t) := by
      apply Finset.sum_le_sum; intro w _
      by_cases hw : w ∈ olds
      · change W w ≤ (if w ∈ olds then W w else 0) + r^t
        simp only [hw,ite_true]; exact le_add_of_nonneg_right (Real.rpow_pos_of_pos hr t).le
      · simpa [hw] using hrest w hw
    _ = (∑ w ∈ olds, W w) + ((Fintype.card O : ℝ)+1)^n*r^t := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [Fintype.card_pi,hcard]
    _ = _ := by simp [olds,Finset.sum_map,hweight]

/-- A one-level partition sum below one forces negative geometric pressure. -/
theorem negative_of_finite_sum {E : Type*} [Fintype E] [Nonempty E] {g : E → ℝ → ℝ}
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (hg : ∀ i, RegularBranch α (g i))
    {n : ℕ} (hs : (∑ w : Fin n → E, intervalLip (wordMap g (List.ofFn w)) ^ t) < 1) :
    ∃ p : ℝ, p < 0 ∧ IntervalPressure g t p := by
  obtain ⟨lam,hlam,h,hp,⟨L,_,hL⟩,he⟩ := Normalization.regular_eigenfunction hα ht hg
  have hc := Normalization.continuousOn_of_log_holder hα hp hL
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  let d (i : E) := derivWithin (g i) I
  have hder (w : List E) : |Normalization.wordDerivative g d w z| ≤ intervalLip (wordMap g w) := by
    have h' := (Normalization.hasDerivWithinAt_word (d := d) (fun i => (hg i).1)
      (fun i x hx => ((hg i).2.1.differentiableOn one_ne_zero x hx).hasDerivWithinAt) w hz).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) z hz)
    rw [← h']
    exact ConformalPressure.derivative_le_lip (IntervalGeometry.word_contDiffOn hg w) hz
  have hle : lam^n*h z ≤ (∑ w : Fin n → E, intervalLip (wordMap g (List.ofFn w)) ^ t)*h z := by
    rw [← Normalization.sum_word_eigenfunction (f := g) (d := d) (fun i => (hg i).1) he n hz,Finset.sum_mul]
    apply Finset.sum_le_sum; intro w _
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hder _) ht.le)
      ((isMaxOn_iff.mp hmax) _ (IntervalGeometry.word_mapsTo hg _ hz)) (hp _).le
      (Real.rpow_nonneg ((abs_nonneg _).trans (hder _)) _)
  have hlt : lam < 1 := by
    by_contra! hl
    exact (not_lt_of_ge (one_le_pow₀ hl)) (((mul_le_mul_iff_left₀ (hp z)).mp hle).trans_lt hs)
  obtain ⟨K,hK⟩ := ExtensionGeometry.exists_attractor hg
  exact ⟨Real.log lam,Real.log_neg hlam hlt,
    ConformalPressure.of_transfer hα hg hK ht.le hlam (hp m) (hp z)
      (fun x hx => ⟨isMinOn_iff.mp hmin _ (hK.subset_I hx),isMaxOn_iff.mp hmax _ (hK.subset_I hx)⟩)
      (fun x hx => he x (hK.subset_I hx))⟩

theorem initial_negative {O C : Type*} [Fintype O] [Fintype C] [Nonempty O]
    {f : O → ℝ → ℝ} {r d t α : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hf : ∀ i, RegularBranch α (f i)) (hr : 0 < r) (hr1 : r < 1) (hm : MapsTo (fun x : ℝ => r*x+d) I I)
    (n : ℕ) (hZ : (∑ w : Fin n → O, intervalLip (wordMap f (List.ofFn w)) ^ t) +
      ((Fintype.card O : ℝ)+1)^n*r^t < 1) :
    ∃ p : ℝ, p < 0 ∧ Tendsto (fun k : ℕ =>
      Real.log (RecordedPressure.part (initial (C := C) f r d).language
        (fun w => intervalLip (wordMap (initial (C := C) f r d).effective w)^t) k) / k) atTop (𝓝 p) := by
  let P := initial (C := C) f r d
  let E := Letter O (Fin 0 × C)
  let : Nonempty E := ⟨Letter.reset⟩
  obtain ⟨p,hp,H⟩ := negative_of_finite_sum hα ht (effective_regular (C := C) f hf hr hr1 hm)
    ((coarse_partition_le (C := C) hf hr hr1 hm ht n).trans_lt hZ)
  refine ⟨p,hp,?_⟩
  have ho (k : ℕ) (w : Fin k → E) : RecordedPressure.Occurs P.language w := by
    let y (j : ℕ) : E := if hj : j < k then w ⟨j,hj⟩ else .reset
    exact ⟨y,initial_language f r d ▸ mem_univ y,fun i => by simp [y,i.isLt]⟩
  change Tendsto (fun k : ℕ => Real.log (RecordedPressure.part P.language _ k) / k) _ _
  simp only [RecordedPressure.part,ho,ite_true]
  exact H

/-- The part of a gap used by the marker may be made arbitrarily small, while
keeping (M+1)r^t above one and the initial effective pressure negative. -/
theorem choose_parameters {O : Type*} [Fintype O] [Nonempty O] {f : O → ℝ → ℝ}
    {α t T ρ δ : ℝ} (hα : 0 < α) (ht : 0 < t) (htT : t < T) (ht₁ : t < 1) (hρ : ρ < 1)
    (hδ : 0 < δ) (hf : ∀ i, RegularBranch α (f i)) (hosc : OpenSetCondition f)
    {K : Set ℝ} (hK : IsAttractor f K) (hd : dimH K < ENNReal.ofReal t) :
    ∃ (V : Set ℝ) (a R : ℝ) (M : ℕ) (r : ℝ), IsOpen V ∧ V ⊆ Ioo 0 1 ∧
      V ⊆ thickening δ K ∧ (∀ i, MapsTo (f i) V V) ∧ Pairwise (fun i j => Disjoint (f i '' V) (f j '' V)) ∧
      0 < R ∧ closedBall a R ⊆ V \ ⋃ i, f i '' closure V ∧
      2 ≤ M ∧ 0 < r ∧ r < 1/3 ∧ r < δ ∧ r < R ∧
      (∀ i x, x ∈ I → r < |derivWithin (f i) I x|) ∧
      ρ + M*r^T = 1 ∧ 1 < ((M:ℝ)+1)*r^t ∧
      MapsTo (fun x : ℝ => r*x+a) I (closedBall a r) ∧
      ∃ p : ℝ, p < 0 ∧ Tendsto (fun k : ℕ => Real.log (RecordedPressure.part
        (initial (C := Fin (M-1)) f r a).language
        (fun w => intervalLip (wordMap (initial (C := Fin (M-1)) f r a).effective w)^t) k)/k) atTop (𝓝 p) := by
  have hd1 : dimH K < 1 := hd.trans_le (by simpa using ENNReal.ofReal_le_ofReal ht₁.le)
  obtain ⟨V,a,R,hV,hVI,hVK,hm,hs,hR,hball⟩ := ExtensionGeometry.feasible_gap hf hosc hK hd1 hδ
  obtain ⟨b,_,_,hb,_,_,_,_,hlow,_⟩ := IntervalGeometry.generator_bounds hf
  have hlim := OpenSetPressure.partition_tends_zero hα hf hosc hK hd
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).exists
  let A := ((Fintype.card O : ℝ)+1)^n
  have hA : 0 < A := by dsimp [A]; positivity
  let δ' := min (1/3:ℝ) (min δ (min R b))
  have hδ' : 0 < δ' := lt_min (by norm_num) (lt_min hδ (lt_min hR hb))
  obtain ⟨M,hM,r,hr,hrδ,hrη,heq,hgt⟩ := Normalization.exists_multiplicity hρ ht htT hδ'
    (show 0 < (1/2 : ℝ) / A from div_pos (by norm_num) hA)
  have h' := lt_min_iff.mp hrδ
  have h'' := lt_min_iff.mp h'.2
  have h''' := lt_min_iff.mp h''.2
  have hmark : MapsTo (fun x : ℝ => r*x+a) I (closedBall a r) := by
    intro x hx; rw [Metric.mem_closedBall,Real.dist_eq]
    simp only [add_sub_cancel_right,abs_mul,abs_of_pos hr,abs_of_nonneg hx.1]
    simpa using mul_le_mul_of_nonneg_left hx.2 hr.le
  have hI : MapsTo (fun x : ℝ => r*x+a) I I := fun x hx =>
    Ioo_subset_Icc_self (hVI (hball (closedBall_subset_closedBall h'''.1.le (hmark hx))).1)
  have hneg := initial_negative (C := Fin (M-1)) hα ht hf hr (h'.1.trans (by norm_num)) hI n
  refine ⟨V,a,R,M,r,hV,hVI,hVK,hm,hs,hR,hball,hM,hr,h'.1,h''.1,h'''.1,
    fun i x hx => h'''.2.trans_le (hlow i x hx),heq,hgt,hmark,hneg ?_⟩
  have hu := (lt_div_iff₀ hA).mp hrη
  change _ + A*r^t < 1; linarith

theorem initial_valid_of_regular {O C : Type*} [Fintype O] [Nonempty O] {f : O → ℝ → ℝ}
    {α r a : ℝ} (hf : ∀ i, RegularBranch α (f i)) (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+a) I I) :
    ∃ b, (initial (C := C) f r a).Valid b := by
  obtain ⟨_,b,_,_,hb,hb1,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  refine ⟨max b r,initial_valid (hb.trans (le_max_left _ _)) (max_lt hb1 hr1) ?_ hr.le (le_max_right _ _) hm⟩
  refine ⟨fun i => (hf i).1,fun i x hx y hy => ?_⟩
  exact (IntervalGeometry.lip_bound (hf i).2.1 hx hy).trans (mul_le_mul_of_nonneg_right
    ((hLip i).trans (le_max_left _ _)) (abs_nonneg _))

/-- The original generators together with the unchanged marker have an
uncountable attractor even when the original attractor is a singleton. Every
closed invariant set for the original maps and the marker contains this set. -/
theorem enduring_subsystem {O C : Type*} [Fintype O] [Nonempty O] [Fintype C]
    {f : O → ℝ → ℝ} {α r a R : ℝ} {V : Set ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (hVI : V ⊆ Ioo 0 1) (hV : ∀ i, MapsTo (f i) V V)
    (hr : 0 < r) (hr1 : r < 1) (hrR : r ≤ R)
    (hball : closedBall a R ⊆ V \ ⋃ i, f i '' closure V)
    (hm : MapsTo (fun x : ℝ => r*x+a) I (closedBall a r)) :
    let P := initial (C := C) f r a
    ∃ K, IsAttractor P.effective K ∧ K = P.attractor ∧ K ⊆ closure V ∧
      ¬ K.Countable ∧ ¬ ((fun x : ℝ => r*x+a) '' K).Countable ∧
      ∀ S : Set ℝ, IsClosed S → S.Nonempty → S ⊆ I → (∀ i, MapsTo (f i) S S) →
        MapsTo (fun x : ℝ => r*x+a) S S → K ⊆ S := by
  let P := initial (C := C) f r a
  let : Nonempty (Letter O (Fin 0 × C)) := ⟨.reset⟩
  let : Nonempty (Letter O C) := ⟨.reset⟩
  let D := fun x : ℝ => r*x+a
  have hmark : MapsTo D I (V \ ⋃ i, f i '' closure V) :=
    fun _ hx => hball (closedBall_subset_closedBall hrR (hm hx))
  have hVcl : closure V ⊆ I := closure_minimal (hVI.trans Ioo_subset_Icc_self) isClosed_Icc
  have hmap : MapsTo D I I := fun _ hx => Ioo_subset_Icc_self (hVI (hmark hx).1)
  have hG := effective_regular (C := C) f hf hr hr1 hmap
  obtain ⟨K,hK⟩ := ExtensionGeometry.exists_attractor hG
  have hsub (S : Set ℝ) (hs : IsClosed S) (hS : S.Nonempty) (hSI : S ⊆ I)
      (hfS : ∀ i, MapsTo (f i) S S) (hDS : MapsTo D S S) : K ⊆ S := by
    apply ExtensionGeometry.subset_of_invariant hG hK hs hS hSI
    rintro (i|_|⟨i,_⟩)
    · exact hfS i
    · exact hDS
    · exact i.elim0
  have hKV : K ⊆ closure V := by
    apply hsub _ isClosed_closure ⟨_,subset_closure (hmark zero_I).1⟩ hVcl
    · intro i
      exact mapsTo_iff_image_subset.mpr (((hf i).2.1.continuousOn.mono hVcl).image_closure.trans
        (closure_mono (hV i).image_subset))
    · exact fun _ hx => subset_closure (hmark (hVcl hx)).1
  obtain ⟨z,hz⟩ := hK.nonempty
  let j := Classical.arbitrary O
  have hneq : D z ≠ f j z := fun he =>
    (hmark (hK.subset_I hz)).2 (he ▸ mem_iUnion.mpr ⟨j,z,hKV hz,rfl⟩)
  have hu : ¬ K.Countable := uncountable_attractor hG hK
    ⟨D z,hK.wordMap_mem [.reset] hz,f j z,hK.wordMap_mem [.old j] hz,hneq⟩
  have hinj : InjOn D K := by
    intro x _ y _ he
    change r*x+a = r*y+a at he
    exact (mul_right_inj' hr.ne').mp (add_right_cancel he)
  have hRaw : ∀ i, RegularBranch α (P.raw i) := by
    rintro (i|_|c)
    · exact hf i
    · exact affine_regular hr hr1 hmap
    · have he : P.raw (.tag c) = D := funext fun x => by simp [P,initial,Model.raw,D]
      rw [he]; exact affine_regular hr hr1 hmap
  obtain ⟨b,hb⟩ := initial_valid_of_regular (C := C) hf hr hr1 hmap
  have hp := P.isAttractor hb
  have heq : K = P.attractor := by
    apply Subset.antisymm
    · exact hsub _ hp.isCompact.isClosed hp.nonempty hp.subset_I
        (fun i _ hx => hp.wordMap_mem [.old i] hx) (fun _ hx => hp.wordMap_mem [.reset] hx)
    · apply ExtensionGeometry.subset_of_invariant hRaw hp hK.isCompact.isClosed hK.nonempty hK.subset_I
      rintro (i|_|c) x hx
      · exact hK.wordMap_mem [.old i] hx
      · exact hK.wordMap_mem [.reset] hx
      · simpa [P,initial,Model.raw] using (show r*x+a ∈ K from hK.wordMap_mem [.reset] hx)
  exact ⟨K,hK,heq,hKV,hu,fun H => hu (countable_of_injective_of_countable_image hinj H),hsub⟩

end SmoothDimensionDrop.Marker
