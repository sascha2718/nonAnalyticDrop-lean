module

public import SmoothDimensionDrop.NegativePressure
public import SmoothDimensionDrop.PhysicalSeparation
public import SmoothDimensionDrop.StageDimension
public import SmoothDimensionDrop.StageMarking

@[expose] public section

/-! Physical and pressure estimates for a finite perturbation round. -/

namespace SmoothDimensionDrop.FinitePerturbation

open Set Filter Topology BlockGeometry RecordedStage IndexedCopies FiniteStage
open scoped ContDiff NNReal

variable {C : Type*} [Fintype C] {t r : ℝ}

/-- A finite round can satisfy a prescribed Cᵏ budget, a strict dimension
lower bound, and one word inequality simultaneously. -/
theorem refinable (ht1 : t < 1) (hr : 0 < r) (hr12 : r < 1/12)
    (hfull : 1 < ((Fintype.card C:ℝ)+2)*r^t) : Refinable C t r := by
  obtain ⟨E,hEI,hE,H⟩ := Marker.enduring_subsystem hr hr12
  have hpersist (S : Stage C t r) : E ⊆ S.model.attractor := by
    obtain ⟨_,P,⟨b,hb⟩,-⟩ := S
    have hA := P.isAttractor hb
    exact H _ hA.isCompact.isClosed hA.nonempty hA.subset_I
      (fun _ hy => hA.wordMap_mem [.old] hy) (fun _ hy => hA.wordMap_mem [.reset] hy)
  intro S v ε k u w hv hvt hε
  obtain ⟨u',w',hne,huw⟩ :
      ∃ u' w' : List (Letter C), u' ≠ w' ∧ (u ≠ w → u' = u ∧ w' = w) := by
    by_cases hh : u = w
    · exact ⟨[],[.reset],by simp,fun h => (h hh).elim⟩
    · exact ⟨u,w,hh,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨s,hvs,hst⟩ := exists_between hvt
  have hs := hv.trans hvs
  let sn : ℝ≥0 := ⟨s,hs.le⟩
  have hreq : PhysicalSeparation.Request S.model.raw E u' w' := by
    obtain ⟨_,P,-,hreg,-,-,himg,-,-⟩ := S
    refine PhysicalSeparation.prepare hreg hEI hE rfl ?_ u' w' hne
    rintro (_|_|c) h
    exacts [(h rfl).elim,Marker.marker_gap hr hr12,himg c]
  obtain ⟨input,hinput,hsep⟩ := PhysicalSeparation.realize_request hreq
  obtain ⟨x₀,hx₀,hshort,hidentify⟩ : ∃ x ∈ S.model.attractor,
      (∀ q : List (Letter C), q ≠ [] → wordMap S.model.raw q x ≠ x) ∧
      ∀ y, input = some y → y = x := by
    cases h : input with
    | none =>
      obtain ⟨x,hx,hx'⟩ := WordSeparation.witness_input S.regular hEI hE []
      exact ⟨x,hpersist S hx,hx',by simp⟩
    | some y =>
      obtain ⟨b₀,hv₀⟩ := S.valid
      obtain ⟨⟨p,x,hx,he⟩,hy⟩ := hinput y h
      exact ⟨y,he ▸ (S.model.isAttractor hv₀).wordMap_mem p (hpersist S hx),hy,by simp⟩
  obtain ⟨A,heq,hm,q,hq,hq'⟩ := S.choose_marks hs hst ht1 hr hr12 hfull ⟨x₀,hx₀⟩ hshort
  have hEA := hpersist A
  obtain ⟨J',P,⟨b,hvalid⟩,hreg₀,hsm,hcpt,himr,hime,hneg₀⟩ := A
  obtain ⟨β,hstable⟩ := P.stable_neighbourhood hvalid hsm hcpt himr hime
  obtain ⟨c₀,_,hc₀,_,_,_,hlo₀⟩ := IntervalGeometry.generator_bounds fun i => (hreg₀ i).c1Branch
  have hreg :
      ∀ᶠ z in 𝓝 P.translation, ∀ i, RegularBranch 1 ((P.withCoefficients z).raw i) := by
    filter_upwards [hstable,P.increment_small hsm hcpt 1 hc₀] with z ⟨hz,_⟩ hsmall i
    rcases i with _|_|c
    · exact hreg₀ .old
    · exact hreg₀ .reset
    have hs' : ContDiff ℝ ∞ ((P.withCoefficients z).raw (.tag c)) :=
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => r*x+1/6).add
        (ContDiff.sum fun j _ => contDiff_const.mul (hsm j))
    refine ⟨hz.full_contracts.maps _,hs'.contDiffOn.of_le (by simp),fun x hx hzero => ?_,
      (IntervalGeometry.intervalLip_le (hz.full_contracts.bound _)).trans_lt hz.lt_one,
      by simpa using IntervalGeometry.exists_derivWithin_lipschitz hs'⟩
    have hinc := (P.increment_smooth hsm z c).differentiable (by simp) x
    rw [show (P.withCoefficients z).raw (.tag c) = P.raw (.tag c) + P.increment z c from
        funext (P.raw_increment z c), derivWithin_add ((hreg₀ (.tag c)).2.1.differentiableOn
        one_ne_zero x hx) hinc.differentiableWithinAt,
      hinc.derivWithin ((uniqueDiffOn_Icc zero_lt_one) x hx)] at hzero
    have h := hlo₀ (.tag c) x hx
    rw [eq_neg_of_add_eq_zero_left hzero, abs_neg] at h
    exact (h.trans_lt (by simpa [iteratedDeriv_one] using hsmall c 1 (by decide) x)).false
  have hinc : ∀ᶠ z in 𝓝 P.translation, ∀ i l, l ≤ k → ∀ x : ℝ,
      |iteratedDeriv l (fun y => copies (P.withCoefficients z) i y-copies P i y) x| ≤ ε := by
    filter_upwards [P.increment_small hsm hcpt k hε] with z hz i l hl x
    cases i with
    | none => simp [copies,Model.raw,iteratedDeriv_fun_const_zero,hε.le]
    | some c => simpa [copies,P.raw_increment] using (hz c l hl x).le
  have hgap : ∀ i : Letter (J'×C), i ≠ .old → MapsTo (P.effective i) I gap := by
    rintro (_|_|e) hi
    exacts [(hi rfl).elim,Marker.marker_gap hr hr12,hime e]
  obtain ⟨B,hB,henergy⟩ := P.positive_pressure_lower_dimension hstable hr (by linarith) hgap sn
    (by exact_mod_cast hst.trans ht1) hq hq'
  have hU := inter_mem hB (hstable.and (hreg.and
    ((P.new_images_near (fun j => (hsm j).continuous) himr hime).and
    ((P.negative_near hneg₀ (hstable.mono fun _ h => h.2)).and hinc))))
  obtain ⟨x,hx,W,hW,hW',hWU,hwit⟩ := hsep P β heq hEA hr.le (by linarith)
    (hstable.mono fun _ hz => hz.1) hreg (fun y hy => (hidentify y hy).symm ▸ hm) _ hU
  obtain ⟨z,hzW,hd⟩ := henergy W hW hW' fun _ hq => (hWU hq).1
  obtain ⟨-,⟨hvz,-⟩,hgz,⟨hzr,hze⟩,hzn,hzi⟩ := hWU hzW
  have hcopies : copies P = copies S.model := by
    funext i; cases i
    exacts [congrFun heq .reset,congrFun heq (.tag _)]
  refine ⟨⟨J',P.withCoefficients z,⟨β,hvz⟩,hgz,hsm,hcpt,hzr,hze,hzn⟩,
    hcopies ▸ hzi,((ENNReal.ofReal_lt_coe_iff (b := sn) hv.le).mpr hvs).trans_le hd,fun h => ?_⟩
  obtain ⟨rfl,rfl⟩ := huw h
  exact ⟨x,hpersist _ hx,hwit z hzW⟩

end SmoothDimensionDrop.FinitePerturbation
