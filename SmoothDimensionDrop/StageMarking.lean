module

public import SmoothDimensionDrop.RecordedMarking
public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.BlockSeparation

@[expose] public section

/-! # Applying the finite marking lemma to an interval stage -/

namespace SmoothDimensionDrop.FiniteStage

open Set Filter Topology Metric BlockGeometry RecordedStage
open scoped ContDiff

variable {O C : Type*} [Fintype O] [Fintype C] {F : O → ℝ → ℝ} {α t r a R : ℝ}

theorem card_counting_letters (C : Type*) [Fintype C] :
    Fintype.card (Letter Unit C) = Fintype.card C + 2 := by
  let e : Letter Unit C ≃ Option (Option C) := {
    toFun := fun | .old _ => none | .reset => some none | .tag c => some (some c)
    invFun := fun | none => .old () | some none => .reset | some (some c) => .tag c
    left_inv := by rintro (i|_|c) <;> rfl
    right_inv := by rintro (_|_|i) <;> rfl }
  simpa using Fintype.card_congr e

theorem choose_return_length {p g m : ℝ} (hp : p<0) (hg : 0<g) :
    ∃ L : ℕ, 0<L ∧ p+Real.log m/L<0 ∧ Real.log m/L<g := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (Real.log m)
  obtain ⟨L,hL,ha,hb⟩ := ((eventually_gt_atTop 0).and
    ((h.eventually_lt_const (show 0 < -p by linarith)).and (h.eventually_lt_const hg))).exists
  exact ⟨L,hL,by linarith,hb⟩

theorem Stage.choose_marks (S : Stage (C := C) F α t r a R) (i₀ : O) {u : ℝ}
    (hu : 0<u) (hut : u<t) (ht1 : t<1) (hf : ∀ i, RegularBranch α (F i))
    (hr : 0<r) (hr1 : r<1) (hlower : ∀ i x, x ∈ I → r ≤ |derivWithin (F i) I x|)
    (hfull : 1 < ((Fintype.card C:ℝ)+2)*r^t) (G : Feasible F)
    (hD : MapsTo (fun x : ℝ => r*x+a) I G.gap)
    (hDB : MapsTo (fun x : ℝ => r*x+a) I (ball a R))
    (x₀ : S.model.attractor)
    (hx : ∀ q : List (Letter O C), q ≠ [] → wordMap S.model.raw q x₀ ≠ x₀) :
    ∃ Sg : Stage (C := C) F α t r a R, Sg.model.raw = S.model.raw ∧
      Nonempty Sg.J ∧ Sg.model.mark x₀ ≠ none ∧
      ∃ q : ℝ, 0<q ∧ Tendsto (fun n : ℕ => Real.log (Sg.model.partition u n)/n) atTop (𝓝 q) := by
  obtain ⟨b,h⟩ := S.valid
  obtain ⟨p₀,hp,hlim⟩ := S.negative
  let : TotallyDisconnectedSpace S.model.attractor :=
    RecordedCovers.disconnected S.model h (hu.trans hut).le ht1 (S.effective_regular hf hr hr1) hp hlim
  have haff (d x y : ℝ) : |(r*x+d)-(r*y+d)| = r*|x-y| := by
    rw [show (r*x+d)-(r*y+d)=r*(x-y) by ring,abs_mul,abs_of_pos hr]
  have hlowF (i) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      r*|x-y| ≤ |F i x - F i y| := by
    obtain ⟨z,hz,he⟩ := IntervalGeometry.secant (hf i).2.1 hx hy
    rw [he]
    exact mul_le_mul_of_nonneg_right (hlower i _ hz) (abs_nonneg _)
  have hlo : Model.Lower S.model.effective r := by
    intro i x hx y hy
    cases i with
    | old i =>
      change _ ≤ |S.model.original i x - S.model.original i y|
      rw [S.original_eq]; exact hlowF i x hx y hy
    | reset =>
      change _ ≤ |(S.model.ratio*x+S.model.offset)-(S.model.ratio*y+S.model.offset)|
      rw [S.ratio_eq,haff]
    | tag j =>
      change _ ≤ |(S.model.ratio*x+S.model.offset+S.model.translation j)-
        (S.model.ratio*y+S.model.offset+S.model.translation j)|
      rw [S.ratio_eq,add_sub_add_right_eq_sub,haff]
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hb : 0 < b := by
    have hd := (hlo .reset 0 h0 1 h1).trans (h.recorded_contracts.bound .reset 0 h0 1 h1)
    simpa using hr.trans_le (by simpa using hd)
  have hi (i) : Function.Injective (S.model.subbranch h i₀ i) := by
    intro x y he
    have hxy := congrArg Subtype.val he
    change S.model.raw (Model.subletter i₀ i) x = S.model.raw (Model.subletter i₀ i) y at hxy
    obtain ⟨z,hz,hd⟩ := IntervalGeometry.secant (S.regular (Model.subletter i₀ i)).2.1
      ((S.model.isAttractor h).subset_I x.2) ((S.model.isAttractor h).subset_I y.2)
    rw [hxy,sub_self,abs_zero] at hd
    have hz' := (S.regular (Model.subletter i₀ i)).2.2.1 z hz
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left
      (abs_ne_zero.mpr hz'))))
  have hDF (x : ℝ) : S.model.raw .reset x = r*x+a := by
    change S.model.ratio*x+S.model.offset=_
    rw [S.ratio_eq,S.offset_eq]
  have hfixed : ¬∃ x, ∀ i, S.model.subbranch h i₀ i x=x := by
    rintro ⟨x,hx⟩
    have hy := congrArg Subtype.val (hx .reset)
    change S.model.raw .reset x = x at hy
    rw [hDF] at hy
    have hxgap : (x:ℝ) ∈ G.gap := hy ▸ hD ((S.model.isAttractor h).subset_I x.2)
    have he := congrArg Subtype.val (hx (.old ()))
    change S.model.original i₀ x = x at he
    rw [S.original_eq] at he
    exact Set.disjoint_left.mp (G.gap_disjoint i₀) hxgap ⟨x,G.gap_region hxgap,he⟩
  have hg := mul_pos (sub_pos.mpr hut) (neg_pos.mpr (Real.log_neg hb h.lt_one))
  obtain ⟨L,hL,hs,hgap⟩ := choose_return_length (m := ((1+Fintype.card C:ℕ):ℝ)) hp hg
  obtain ⟨d,j,hj,hv,hm,p,q,hn,hpos,htlim,hulim⟩ :=
    S.model.choose_supports h hb hr hlo hu.le hut hlim i₀ (by rwa [S.ratio_eq])
      (by rw [S.ratio_eq,S.original_eq]; exact hlowF i₀) hi hfixed
      (by rw [S.ratio_eq,card_counting_letters,Nat.cast_add,Nat.cast_ofNat]; exact Real.log_pos hfull)
      L hL hs hgap x₀ (fun _ v hv => hx v (List.length_pos_iff.mp ((Model.mem_shortWords L v).mp hv).1))
  let P := S.model.openMany d.W d.χ j
  have hraw : P.raw = S.model.raw := S.model.openMany_raw d.W d.χ j
  have hD' : MapsTo (S.model.effective .reset) I (ball a R) := by
    change MapsTo (fun x => S.model.ratio*x+S.model.offset) I (ball a R)
    rw [S.ratio_eq,S.offset_eq]; exact hDB
  let Sg : Stage (C := C) F α t r a R := {
    J := Model.Gates S.J j
    model := P
    original_eq := (S.model.openMany_ratio_original d.W d.χ j).2.trans S.original_eq
    ratio_eq := (S.model.openMany_ratio_original d.W d.χ j).1.trans S.ratio_eq
    offset_eq := (S.model.openMany_offset d.W d.χ j).trans S.offset_eq
    valid := ⟨b,hv⟩
    regular := hraw ▸ S.regular
    smooth := S.model.openMany_cutoffs d.W d.χ _ S.smooth d.smooth j
    compact := S.model.openMany_cutoffs d.W d.χ _ S.compact d.compact j
    image_raw := hraw ▸ S.image_raw
    image_effective := S.model.openMany_affine d.W d.χ (fun f => MapsTo f I (ball a R)) hD' S.image_effective j
    negative := ⟨p,hn,htlim⟩ }
  have hJ : Nonempty (Model.Gates S.J j) := by
    cases j with
    | zero => omega
    | succ j => exact ⟨none⟩
  exact ⟨Sg,hraw,hJ,hm,q,hpos,hulim⟩

end SmoothDimensionDrop.FiniteStage
