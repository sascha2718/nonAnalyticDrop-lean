module

public import SmoothDimensionDrop.PhysicalSeparation
public import SmoothDimensionDrop.Marker
public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.StageDimension
public import SmoothDimensionDrop.StageMarking
public import SmoothDimensionDrop.NegativePressure

@[expose] public section

/-! Physical and pressure estimates for a finite perturbation round. -/

namespace SmoothDimensionDrop.FinitePerturbation

open Set Filter Topology Metric BlockGeometry RecordedStage IndexedCopies
open scoped ContDiff ENNReal NNReal

variable {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]

/-- Smoothness gives the required Hölder derivative on the compact interval. -/
theorem holder_of_smooth {α : ℝ} (hα : α ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin g I x-derivWithin g I y| ≤ H*|x-y|^α := by
  have hc : ContDiffOn ℝ 1 (derivWithin g I) I :=
    hg.contDiffOn.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨L,L.coe_nonneg,fun x hx y hy => ?_⟩
  have hd : |x-y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
  have he : |x-y| ≤ |x-y|^α := by
    by_cases hz : x=y
    · subst y; simp [Real.zero_rpow_nonneg]
    · simpa using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hz)) hd hα
  exact (show |derivWithin g I x-derivWithin g I y| ≤ L*|x-y| by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left he L.coe_nonneg)

omit [Fintype O] [Fintype C] in
theorem smooth_tag (P : Model O C J) (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (c : C) :
    ContDiff ℝ ∞ (P.raw (.tag c)) := by
  apply ContDiff.add (f := fun x : ℝ => P.ratio*x+P.offset) (by fun_prop)
  exact ContDiff.sum fun j _ => contDiff_const.mul (hs j)

/-- Injectivity, regularity, and strict contraction of all physical branches
persist throughout a neighbourhood of the frozen coefficients. -/
theorem regular_near (P : Model O C J) {α β : ℝ} (hα : α ≤ 1)
    (hg : ∀ i, RegularBranch α (P.raw i))
    (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (hc : ∀ j, HasCompactSupport (P.cutoff j))
    (hβ : β < 1) (hv : ∀ᶠ z in 𝓝 P.translation, Contracts (P.withCoefficients z).raw β) :
    ∀ᶠ z in 𝓝 P.translation, ∀ i, RegularBranch α ((P.withCoefficients z).raw i) := by
  let : Nonempty (Letter O C) := ⟨.reset⟩
  obtain ⟨a,_,_,ha,_,_,_,_,hlo,_⟩ := IntervalGeometry.generator_bounds hg
  filter_upwards [hv,P.increment_small hs hc 1 ha] with z hz hsmall i
  cases i with
  | old i => exact hg (.old i)
  | reset => exact hg .reset
  | tag c =>
    have hs' := smooth_tag (P.withCoefficients z) hs c
    refine ⟨hz.maps _,hs'.contDiffOn.of_le (by simp),?_,(Marker.intervalLip_le (hz.bound _)).trans_lt hβ,
      holder_of_smooth hα hs'⟩
    intro x hx hzero
    have hi : (P.withCoefficients z).raw (.tag c) = P.raw (.tag c) + P.increment z c :=
      funext (P.raw_increment z c)
    have hinc := (P.increment_smooth hs z c).differentiable (by simp) x
    have hbase := (smooth_tag P hs c).differentiable (by simp) x
    rw [hi,derivWithin_add hbase.differentiableWithinAt hinc.differentiableWithinAt,
      hinc.derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)] at hzero
    have h' : derivWithin (P.raw (.tag c)) I x = -deriv (P.increment z c) x := eq_neg_of_add_eq_zero_left hzero
    apply (not_lt_of_ge (hlo (.tag c) x hx))
    rw [h',abs_neg]
    simpa [iteratedDeriv_one] using hsmall c 1 (by decide) x

omit [Fintype O] in
theorem increment_copies (P : Model O C J) (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j))
    (hc : ∀ j, HasCompactSupport (P.cutoff j)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 P.translation, ∀ i l, l ≤ k → ∀ x : ℝ,
      |iteratedDeriv l (fun y => copies (P.withCoefficients z) i y-copies P i y) x| ≤ ε := by
  filter_upwards [P.increment_small hs hc k hε] with z hz i l hl x
  cases i with
  | none => simp [copies,Model.raw,Model.withCoefficients,iteratedDeriv_fun_const_zero,hε.le]
  | some c =>
    have hh : (fun y => copies (P.withCoefficients z) (some c) y - copies P (some c) y) = P.increment z c :=
      funext fun y => by change (P.withCoefficients z).raw (.tag c) y - P.raw (.tag c) y = _; rw [P.raw_increment z c y]; ring
    rw [hh]; exact (hz c l hl x).le

open FiniteStage

/-- Fixed geometric data of the affine marker. -/
structure Geometry {O : Type*} (F : O → ℝ → ℝ) (r a R : ℝ) where
  region : Set ℝ
  inside : region ⊆ Ioo 0 1
  old_maps : ∀ i, MapsTo (F i) region region
  old_disjoint : Pairwise fun i j => Disjoint (F i '' region) (F j '' region)
  gap : closedBall a R ⊆ region \ ⋃ i, F i '' closure region
  marker : MapsTo (fun x : ℝ => r*x+a) I (closedBall a r)
  small : r < R

variable {F : O → ℝ → ℝ} {α t r a R : ℝ}

omit [Fintype O] in
theorem Geometry.disjoint (D : Geometry F r a R) (i : O) :
    Disjoint (closedBall a R) (F i '' D.region) := by
  apply Set.disjoint_left.mpr; intro x hx hy
  exact (D.gap hx).2 (mem_iUnion.mpr ⟨i,image_mono subset_closure hy⟩)

omit [Fintype O] in
def Geometry.feasible (D : Geometry F r a R) (hF : ∀ i, RegularBranch α (F i)) : Feasible F where
  region := D.region
  gap := closedBall a R
  compact_gap := isCompact_closedBall _ _
  gap_unit := fun _ hx => Ioo_subset_Icc_self (D.inside (D.gap hx).1)
  gap_region := fun _ hx => (D.gap hx).1
  maps_region := D.old_maps
  maps_unit := fun i => (hF i).1
  cont := fun i => (hF i).2.1.continuousOn
  originals_disjoint := fun _ _ h => D.old_disjoint h
  gap_disjoint := D.disjoint

omit [Fintype O] in
theorem Geometry.margin (D : Geometry F r a R) (hr : 0 < r) :
    ∃ η > 0, ball a R ⊆ Icc η (1-η) := by
  have hR := hr.trans D.small
  have hmin : a-R ∈ closedBall a R := by simp [Metric.mem_closedBall,abs_of_nonneg hR.le]
  have hmax : a+R ∈ closedBall a R := by simp [Metric.mem_closedBall,abs_of_nonneg hR.le]
  have hlo := (D.inside (D.gap hmin).1).1
  have hhi := (D.inside (D.gap hmax).1).2
  refine ⟨min (a-R) (1-(a+R)),lt_min hlo (sub_pos.mpr hhi),?_⟩
  intro x hx
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
  exact ⟨(min_le_left _ _).trans (by linarith [hx.1]),
    by linarith [min_le_right (a-R) (1-(a+R)),hx.2]⟩

theorem Geometry.enduring [Nonempty O] (D : Geometry F r a R) (hF : ∀ i, RegularBranch α (F i))
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ E : Set ℝ, E ⊆ I ∧ E ⊆ D.region ∧ ¬ E.Countable ∧
      ∀ S : Stage (C := C) F α t r a R, E ⊆ S.model.attractor := by
  obtain ⟨K,hK,_,_,_,hu,H⟩ := Marker.enduring_subsystem (C := C) hF D.inside D.old_maps
    hr hr1 D.small.le D.gap D.marker
  let E := (fun x : ℝ => r*x+a) '' K
  have he : E ⊆ D.region := by
    rintro _ ⟨x,hx,rfl⟩
    exact (D.gap (closedBall_subset_closedBall D.small.le (D.marker (hK.subset_I hx)))).1
  refine ⟨E,he.trans (D.inside.trans Ioo_subset_Icc_self),he,hu,?_⟩
  intro S
  obtain ⟨b,hb⟩ := S.valid
  have hA := S.model.isAttractor hb
  have hfi (i : O) : MapsTo (F i) S.model.attractor S.model.attractor := by
    intro x hx
    simpa only [S.original_eq] using (show S.model.original i x ∈ S.model.attractor from hA.wordMap_mem [.old i] hx)
  have hD : MapsTo (fun x : ℝ => r*x+a) S.model.attractor S.model.attractor := by
    intro x hx
    simpa only [S.ratio_eq,S.offset_eq] using (show S.model.ratio*x+S.model.offset ∈ S.model.attractor from hA.wordMap_mem [.reset] hx)
  exact fun _ ⟨x,hx,he⟩ => he ▸ hD (H _ hA.isCompact.isClosed hA.nonempty hA.subset_I hfi hD hx)

theorem Geometry.prepare (D : Geometry F r a R) (S : Stage (C := C) F α t r a R)
    {E : Set ℝ} (hEI : E ⊆ I) (hEV : E ⊆ D.region) (hE : ¬ E.Countable)
    (u w : List (Letter O C)) (hne : u ≠ w) : PhysicalSeparation.Request S.model.raw E u w := by
  let K := closedBall a R
  have hm (i : Letter O C) (hi : component i = none) : MapsTo (S.model.raw i) I K := by
    cases i with
    | old j => cases hi
    | reset =>
      change MapsTo (fun x : ℝ => S.model.ratio*x+S.model.offset) I K
      rw [S.ratio_eq,S.offset_eq]; exact (D.marker).mono_right (closedBall_subset_closedBall D.small.le)
    | tag c => exact (S.image_raw c).mono_right ball_subset_closedBall
  have hreg := D.inside.trans Ioo_subset_Icc_self
  refine PhysicalSeparation.prepare (J := K) S.regular hEI hEV hE ?_ ?_ ?_ ?_ u w hne
  · rintro (j|_|c) x hx
    · change S.model.original j x ∈ D.region
      rw [S.original_eq]; exact D.old_maps j hx
    · exact (D.gap (hm .reset rfl (hreg hx))).1
    · exact (D.gap (hm (.tag c) rfl (hreg hx))).1
  · change Pairwise fun i j : O => Disjoint (S.model.original i '' _) (S.model.original j '' _)
    rw [S.original_eq]; exact D.old_disjoint
  · intro i
    change Disjoint K (S.model.original i '' D.region); rw [S.original_eq]; exact D.disjoint i
  · exact fun i hi => (hm i hi).mono_left hreg

/-- A finite round can satisfy a prescribed Cᵏ budget, a strict dimension
lower bound, and one word inequality simultaneously. -/
theorem Geometry.refinable [Nonempty O] [Nonempty C] (D : Geometry F r a R)
    (hα : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r) (hr3 : r < 1/3)
    (hF : ∀ i, RegularBranch α (F i)) (hlo : ∀ i x, x ∈ I → r ≤ |derivWithin (F i) I x|)
    (hfull : 1 < ((Fintype.card C:ℝ)+2)*r^t) : Refinable (C := C) F α t r a R := by
  classical
  let : Nonempty (Letter O C) := ⟨.reset⟩
  have hr1 : r < 1 := hr3.trans (by norm_num)
  obtain ⟨E,hEI,hEV,hE,hpersist⟩ := D.enduring (C := C) (t := t) hF hr hr1
  obtain ⟨η,hη,hηI⟩ := D.margin hr
  have hDB := D.marker.mono_right (closedBall_subset_ball D.small)
  have hDC := D.marker.mono_right (closedBall_subset_closedBall D.small.le)
  intro S v ε k u w hv hvt hε
  let s := (v+t)/2
  have hvs : v < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  have hs := hv.trans hvs
  let sn : ℝ≥0 := ⟨s,hs.le⟩
  have H (u w : List (Letter O C)) (hne : u ≠ w) :
      ∃ S' : Stage (C := C) F α t r a R,
        (∀ i l, l ≤ k → ∀ x, |iteratedDeriv l (fun y => copies S'.model i y-copies S.model i y) x| ≤ ε) ∧
        ENNReal.ofReal v < dimH S'.model.attractor ∧
        ∃ x ∈ S'.model.attractor, wordMap S'.model.raw u x ≠ wordMap S'.model.raw w x := by
    obtain ⟨input,hinput,hsep⟩ := PhysicalSeparation.realize_request (D.prepare S hEI hEV hE u w hne)
    obtain ⟨b₀,hv₀⟩ := S.valid
    obtain ⟨x₀,hx₀,hshort,hidentify⟩ : ∃ x ∈ S.model.attractor,
        (∀ q : List (Letter O C), q ≠ [] → wordMap S.model.raw q x ≠ x) ∧
        ∀ y, input = some y → y = x := by
      cases h : input with
      | none =>
        obtain ⟨x,hx,hx'⟩ := WordSeparation.witness_input S.regular hEI hE []
        exact ⟨x,hpersist S hx,hx',by simp⟩
      | some y =>
        obtain ⟨⟨p,x,hx,he⟩,hy⟩ := hinput y h
        exact ⟨y,he ▸ (S.model.isAttractor hv₀).wordMap_mem p (hpersist S hx),hy,by simp⟩
    obtain ⟨A,heq,hJ,hm,q,hq,hq'⟩ := S.choose_marks (Classical.arbitrary O) hs hst ht1 hF
      hr hr1 hlo hfull (D.feasible hF) hDC hDB ⟨x₀,hx₀⟩ hshort
    let : Nonempty A.J := hJ
    let P := A.model
    obtain ⟨b,hvalid⟩ := A.valid
    have hF' : ∀ i, RegularBranch α (P.original i) := by dsimp [P]; rw [A.original_eq]; exact hF
    have hratio : P.ratio = r := A.ratio_eq
    have hr' : 0 < P.ratio := hratio.symm ▸ hr
    have hr3' : P.ratio < 1/3 := hratio.symm ▸ hr3
    have hr1' : P.ratio < 1 := hratio.symm ▸ hr1
    let G : Feasible P.original := A.original_eq.symm ▸ D.feasible hF
    have hgap : G.gap = closedBall a R := by
      have tran (f' : O → ℝ → ℝ) (he : F = f') :
          (he ▸ D.feasible hF : Feasible f').gap = closedBall a R := by subst f'; rfl
      exact tran _ _
    have hgap' (i : Letter O (A.J×C)) (hi : component i = none) : MapsTo (P.effective i) I (interior G.gap) := by
      rw [hgap]
      have hsub : ball a R ⊆ interior (closedBall a R) := IsOpen.subset_interior_iff isOpen_ball |>.mpr ball_subset_closedBall
      cases i with
      | old j => cases hi
      | reset =>
        change MapsTo (fun x : ℝ => P.ratio*x+P.offset) I _
        rw [hratio,show P.offset=a from A.offset_eq]
        exact hDB.mono_right hsub
      | tag e => exact (A.image_effective e).mono_right hsub
    have hmr (c : C) := (A.image_raw c).mono_right hηI
    have hme (e : A.J×C) := (A.image_effective e).mono_right hηI
    obtain ⟨β,_,hβ,hstable⟩ := P.stable_neighbourhood hvalid A.smooth A.compact hη hmr hme
    have hneg := P.negative_near hF' hr' hr1' ht A.negative hstable
    have hreg := regular_near P hα1 A.regular A.smooth A.compact hβ (hstable.mono fun _ hz => hz.1.full_contracts)
    have himg := P.new_images_near (ball a R) isOpen_ball (fun j => (A.smooth j).continuous) A.image_raw A.image_effective
    have hinc := increment_copies P A.smooth A.compact k hε
    have hsnn : (⟨s,hs.le⟩ : ℝ≥0) < 1 := by exact_mod_cast hst.trans ht1
    obtain ⟨B,hB,henergy⟩ := P.positive_pressure_lower_dimension hα hF' hvalid hr' hr3' G hgap' A.smooth A.compact
      hη hmr hme ⟨s,hs.le⟩ hsnn hq hq'
    let U := {z : A.J×C → ℝ | z ∈ B ∧ (P.withCoefficients z).Valid β ∧
      (∀ i, RegularBranch α ((P.withCoefficients z).raw i)) ∧
      (∀ c, MapsTo ((P.withCoefficients z).raw (.tag c)) I (ball a R)) ∧
      (∀ e, MapsTo ((P.withCoefficients z).effective (.tag e)) I (ball a R)) ∧
      Negative (P.withCoefficients z) t ∧ ∀ i l, l ≤ k → ∀ x : ℝ,
        |iteratedDeriv l (fun y => copies (P.withCoefficients z) i y - copies P i y) x| ≤ ε}
    have hU : U ∈ 𝓝 P.translation := by
      filter_upwards [hB,hstable,hreg,himg,hneg,hinc] with z hz hz' hh hmap hn hi
      exact ⟨hz,hz'.1,hh,hmap.1,hmap.2,hn,hi⟩
    obtain ⟨x,hx,W,hW,hW',hWU,hwit⟩ := hsep P α b β heq (hpersist A) hvalid hr'.le hr3' hβ
      (fun i => (hF' i).2.1.continuousOn) (hstable.mono fun _ hz => hz.1.recorded_contracts) hreg
      (fun y hy => (hidentify y hy).symm ▸ hm) U hU
    obtain ⟨z,hzW,hd⟩ := exists_in_open_of_ae_boxes
      (D := fun z => (sn : ℝ≥0∞) ≤ dimH (P.withCoefficients z).attractor) henergy hW hW' (fun _ hq => (hWU hq).1)
    obtain ⟨_,hvz,hgz,hzr,hze,hzn,hzi⟩ := hWU hzW
    let S' : Stage (C := C) F α t r a R :=
      ⟨A.J,P.withCoefficients z,A.original_eq,A.ratio_eq,A.offset_eq,⟨β,hvz⟩,hgz,
        A.smooth,A.compact,hzr,hze,hzn⟩
    have hcopies : copies P = copies S.model := by
      funext i; cases i with
      | none => exact congrFun heq .reset
      | some c => exact congrFun heq (.tag c)
    have hv' : ENNReal.ofReal v < (sn : ℝ≥0∞) := by
      have hsn : sn = s.toNNReal := NNReal.eq (Real.coe_toNNReal _ hs.le).symm
      rw [hsn]; exact (ENNReal.ofReal_lt_ofReal_iff hs).mpr hvs
    refine ⟨S',?_,hv'.trans_le hd,x,hpersist S' hx,hwit z hzW⟩
    intro i l hl x
    rw [← hcopies]
    exact hzi i l hl x
  by_cases hh : u = w
  · obtain ⟨S',h₁,h₂,_⟩ := H [] [.reset] (by simp)
    exact ⟨S',h₁,h₂,fun h => (h hh).elim⟩
  · obtain ⟨S',h₁,h₂,h₃⟩ := H u w hh
    exact ⟨S',h₁,h₂,fun _ => h₃⟩

end SmoothDimensionDrop.FinitePerturbation
