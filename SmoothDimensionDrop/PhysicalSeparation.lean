module

public import SmoothDimensionDrop.WordSeparation
public import SmoothDimensionDrop.BlockSeparation
public import SmoothDimensionDrop.StageStability

@[expose] public section

/-! Finite word witnesses in the parameter neighbourhood of a marked stage. -/

namespace SmoothDimensionDrop.PhysicalSeparation

open Set Filter Topology
open BlockGeometry

/-- After cancellation, only a first difference between two copies can
require an additional marked point. -/
inductive Request {O C : Type*} (g : Letter O C → ℝ → ℝ)
    (S : Set ℝ) (u v : List (Letter O C)) : Prop
  | separated (x : ℝ) (hx : x ∈ S) (hne : wordMap g u x ≠ wordMap g v x)
  | mark (p w q : List (Letter O C)) (c : C) (a : Letter O C)
      (ha : a = .reset ∨ ∃ c' ≠ c, a = .tag c')
      (huv : (u = p ++ .tag c :: w ∧ v = p ++ a :: q) ∨
             (v = p ++ .tag c :: w ∧ u = p ++ a :: q))
      (x : ℝ) (hx : x ∈ S)
      (hfree : ∀ s : List (Letter O C), s ≠ [] → wordMap g s (wordMap g w x) ≠ wordMap g w x)

/-- At every input in the feasible set the first letters of two different
geometric types give distinct outputs. -/
private theorem component_ne {O C : Type*} {g : Letter O C → ℝ → ℝ} {V J : Set ℝ}
    (hm : ∀ i, MapsTo (g i) V V)
    (hdis : Pairwise (fun i j : O => Disjoint (g (.old i) '' V) (g (.old j) '' V)))
    (hJ : ∀ i : O, Disjoint J (g (.old i) '' V)) (hcopy : ∀ a, component a = none → MapsTo (g a) V J)
    {i j : Letter O C} (hij : component i ≠ component j) (w v : List (Letter O C)) {x} (hx : x ∈ V) :
    wordMap g (i::w) x ≠ wordMap g (j::v) x := by
  have hw (q : List (Letter O C)) : MapsTo (wordMap g q) V V := by
    induction q with
    | nil => exact mapsTo_id _
    | cons a q ih => exact (hm a).comp ih
  have hnone {a : Letter O C} (ha : component a = none) (q : List (Letter O C)) :
      g a (wordMap g q x) ∈ J := hcopy a ha (hw q hx)
  have hol (a : O) (q : List (Letter O C)) : g (.old a) (wordMap g q x) ∈ g (.old a) '' V :=
    mem_image_of_mem _ (hw q hx)
  cases i <;> cases j <;> simp [component] at hij
  all_goals intro he; change g _ (wordMap g w x) = g _ (wordMap g v x) at he
  case old.old i j => exact Set.disjoint_left.mp (hdis hij) (hol i w) (he.symm ▸ hol j v)
  case old.reset i => exact Set.disjoint_left.mp (hJ i) (hnone (a := .reset) rfl v) (he ▸ hol i w)
  case old.tag i c => exact Set.disjoint_left.mp (hJ i) (hnone (a := .tag c) rfl v) (he ▸ hol i w)
  case reset.old j => exact Set.disjoint_left.mp (hJ j) (hnone (a := .reset) rfl w) (he.symm ▸ hol j v)
  case tag.old c j => exact Set.disjoint_left.mp (hJ j) (hnone (a := .tag c) rfl w) (he.symm ▸ hol j v)

/-- Choose the point to mark before constructing the finite collection of
gates. Its input avoids fixed points of every nonempty word. -/
theorem prepare {O C : Type*} [Fintype O] [Fintype C] {g : Letter O C → ℝ → ℝ} {α : ℝ}
    {V J S : Set ℝ} (hg : ∀ i, RegularBranch α (g i))
    (hSI : S ⊆ I) (hSV : S ⊆ V) (hS : ¬ S.Countable)
    (hm : ∀ i, MapsTo (g i) V V)
    (hdis : Pairwise (fun i j : O => Disjoint (g (.old i) '' V) (g (.old j) '' V)))
    (hJ : ∀ i : O, Disjoint J (g (.old i) '' V)) (hcopy : ∀ a, component a = none → MapsTo (g a) V J)
    (u v : List (Letter O C)) (hne : u ≠ v) : Request g S u v := by
  let : Nonempty (Letter O C) := ⟨.reset⟩
  obtain ⟨p,l,k,hu,hv,hd⟩ := Words.exists_common_prefix u v
  have hlk : l ≠ k := fun h => hne (hu.trans ((congrArg (p++·) h).trans hv.symm))
  have oldWitness {x : ℝ} (hx : x ∈ S) (h : wordMap g l x ≠ wordMap g k x) : Request g S u v := by
    apply Request.separated x hx
    rw [hu,hv,wordMap_append,wordMap_append]
    exact fun e => h (WordSeparation.word_injective hg p (IntervalGeometry.word_mapsTo hg l (hSI hx))
      (IntervalGeometry.word_mapsTo hg k (hSI hx)) e)
  cases l with
  | nil =>
    obtain ⟨x,hx,hw⟩ := WordSeparation.witness_input hg hSI hS []
    exact oldWitness hx (Ne.symm (hw k (Ne.symm hlk)))
  | cons i w =>
    cases k with
    | nil =>
      obtain ⟨x,hx,hw⟩ := WordSeparation.witness_input hg hSI hS []
      exact oldWitness hx (hw _ (List.cons_ne_nil _ _))
    | cons j q =>
      by_cases htype : component i = component j
      · have h := hd i j w q rfl rfl
        have mk (c : C) (a : Letter O C) (w' q' : List (Letter O C))
            (ha : a = .reset ∨ ∃ c' ≠ c, a = .tag c')
            (H : (u = p ++ .tag c :: w' ∧ v = p ++ a :: q') ∨ (v = p ++ .tag c :: w' ∧ u = p ++ a :: q')) :
            Request g S u v := by
          obtain ⟨x,hx,hx'⟩ := WordSeparation.witness_input hg hSI hS w'
          exact .mark p w' q' c a ha H x hx hx'
        cases i <;> cases j <;> simp [component] at htype h
        case old.old i j => exact (h htype).elim
        case reset.tag c => exact mk c .reset q w (Or.inl rfl) (Or.inr ⟨hv,hu⟩)
        case tag.reset c => exact mk c .reset w q (Or.inl rfl) (Or.inl ⟨hu,hv⟩)
        case tag.tag c c' => exact mk c (.tag c') w q (Or.inr ⟨c',Ne.symm h,rfl⟩) (Or.inl ⟨hu,hv⟩)
      · obtain ⟨x,hx,_⟩ := WordSeparation.witness_input hg hSI hS []
        exact oldWitness hx (component_ne hm hdis hJ hcopy htype w q (hSV hx))

open RecordedStage

/-- Record a finite word evaluated at a fixed input, reading the labels at the
points where the branches actually act. -/
noncomputable def recordedWord {O C J : Type*} [Fintype J] (P : Model O C J)
    (x : ℝ) : List (Letter O C) → List (Letter O (J × C))
  | [] => []
  | a::w => P.label (wordMap P.raw w x) a :: recordedWord P x w

theorem effective_eval_tendsto {O E : Type*} (F : O → ℝ → ℝ) (r d : ℝ)
    (hF : ∀ i, ContinuousOn (F i) I) (z₀ : E → ℝ)
    (hm : ∀ᶠ z in 𝓝 z₀, ∀ a, MapsTo (branch F r d z a) I I)
    (w : List (Letter O E)) {x : ℝ} (hx : x ∈ I) :
    Tendsto (fun z => wordMap (branch F r d z) w x) (𝓝 z₀) (𝓝 (wordMap (branch F r d z₀) w x)) := by
  have he {z : E → ℝ} (hz : ∀ a, MapsTo (branch F r d z a) I I) (q : List (Letter O E)) :
      wordMap (branch F r d z) q x ∈ I := by
    induction q with
    | nil => exact hx
    | cons a q ih => exact hz a ih
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    cases a with
    | old i =>
      exact (hF i _ (he (mem_of_mem_nhds hm) w)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ih,hm.mono fun _ hz => he hz w⟩)
    | reset => exact (ih.const_mul r).add_const d
    | tag e => exact ((ih.const_mul r).add_const d).add (continuous_apply e).continuousAt

/-- Flatness freezes every finite word recording on a neighbourhood in the
full translation space. Only the original generators need to be continuous on I. -/
theorem freeze_word {O C J : Type*} [Fintype J] (P : Model O C J) {b : ℝ}
    (h : P.Valid b) (hF : ∀ i, ContinuousOn (P.original i) I)
    (hm : ∀ᶠ z in 𝓝 P.translation, ∀ a, MapsTo ((P.withCoefficients z).effective a) I I)
    (w : List (Letter O C)) {x : ℝ} (hx : x ∈ P.attractor) :
    ∀ᶠ z in 𝓝 P.translation, wordMap (P.withCoefficients z).raw w x =
      wordMap (P.withCoefficients z).effective (recordedWord P x w) x := by
  classical
  have hxI : x ∈ I := by obtain ⟨v,rfl⟩ := hx; exact project_mem h.full_contracts h.nonneg h.lt_one v
  have hall (q : List (Letter O C)) : wordMap P.raw q x ∈ P.attractor := by
    induction q with
    | nil => exact hx
    | cons a q ih => exact P.raw_mem h a ih
  induction w with
  | nil => exact .of_forall (fun _ => rfl)
  | cons a w ih =>
    let y := wordMap P.raw w x
    have heq : wordMap P.effective (recordedWord P x w) x = y := (mem_of_mem_nhds ih).symm
    have ht := effective_eval_tendsto P.original P.ratio P.offset hF P.translation hm (recordedWord P x w) hxI
    change Tendsto (fun z => wordMap (P.withCoefficients z).effective (recordedWord P x w) x)
      (𝓝 P.translation) (𝓝 (wordMap P.effective (recordedWord P x w) x)) at ht
    rw [heq] at ht
    have hnear := ht (h.flat y (hall w))
    filter_upwards [ih,hnear] with z hz hflat
    let y' := wordMap (P.withCoefficients z).effective (recordedWord P x w) x
    change (P.withCoefficients z).raw a (wordMap (P.withCoefficients z).raw w x) =
      (P.withCoefficients z).effective (P.label y a) y'
    rw [hz]
    cases a with
    | old i => rfl
    | reset => rfl
    | tag c =>
      change P.ratio*y'+P.offset+(∑ j, z (j,c)*P.cutoff j y') = _
      have ht' : ∀ j, P.cutoff j y' = (if P.mark y = some j then 1 else 0) := hflat.2
      cases hmark : P.mark y with
      | none => simp [ht',hmark,Model.label,Model.withCoefficients,Model.effective,branch]
      | some j => simp [ht',hmark,Model.label,Model.withCoefficients,Model.effective,branch]

/-- Two effective finite words with distinct affine first labels differ at
some parameter arbitrarily close to the frozen coefficients. -/
theorem tagged_dense {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ} (hr : 0 ≤ r)
    (hr₃ : r < 1/3) (hb : b < 1) (z₀ : E → ℝ)
    (hc : ∀ᶠ z in 𝓝 z₀, Contracts (branch F r d z) b)
    (e : E) (a : Letter O E) (ha : a = .reset ∨ ∃ j ≠ e, a = .tag j)
    (w v : List (Letter O E)) {x : ℝ} (hx : x ∈ I) {U : Set (E → ℝ)} (hU : U ∈ 𝓝 z₀) :
    ∃ z ∈ U, wordMap (branch F r d z) (.tag e :: w) x ≠ wordMap (branch F r d z) (a :: v) x := by
  classical
  have ht : Tendsto (Function.update z₀ e) (𝓝 (z₀ e)) (𝓝 z₀) := by
    have h := (continuous_const.update e continuous_id : Continuous (Function.update z₀ e)).continuousAt (x := z₀ e)
    simpa [Function.update_eq_self] using h.tendsto
  obtain ⟨s,hs,hs',hs''⟩ := ((frequently_gt_nhds (z₀ e)).and_eventually (ht (inter_mem hU hc))).exists
  let z := Function.update z₀ e s
  have hcoord (i : E) (hi : i ≠ e) : z₀ i = z i := (Function.update_of_ne hi ..).symm
  have hz : z₀ e < z e := by simpa [z] using hs
  have hbase : Contracts (branch F r d z₀) b := hc.self_of_nhds
  rcases WordSeparation.tagged_pair F hr hr₃ hb e hcoord hbase hs'' hz a ha w v hx
    with h|h
  · exact ⟨_,mem_of_mem_nhds hU,h⟩
  · exact ⟨_,hs',h⟩

/-- On the open set where the finite recording is frozen, word separation at
one parameter persists on an open neighbourhood of that parameter. -/
private theorem separating_open_of_dense {O C J : Type*} [Fintype J] (P : Model O C J)
    {b : ℝ} (h : P.Valid b) (hF : ∀ i, ContinuousOn (P.original i) I)
    (hm : ∀ᶠ z in 𝓝 P.translation, ∀ a, MapsTo ((P.withCoefficients z).effective a) I I)
    (u v : List (Letter O C)) {x : ℝ} (hx : x ∈ P.attractor)
    (hdense : ∀ B ∈ 𝓝 P.translation, ∃ z ∈ B,
      wordMap (P.withCoefficients z).raw u x ≠ wordMap (P.withCoefficients z).raw v x)
    {U : Set (J × C → ℝ)} (hU : U ∈ 𝓝 P.translation) :
    ∃ W : Set (J × C → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∀ z ∈ W, wordMap (P.withCoefficients z).raw u x ≠ wordMap (P.withCoefficients z).raw v x := by
  let raw (z : J × C → ℝ) (w : List (Letter O C)) := wordMap (P.withCoefficients z).raw w x
  let eff (z : J × C → ℝ) (w : List (Letter O C)) := wordMap (P.withCoefficients z).effective (recordedWord P x w) x
  have hN : ∀ᶠ z in 𝓝 P.translation, z ∈ U ∧ (∀ a, MapsTo ((P.withCoefficients z).effective a) I I)
      ∧ raw z u = eff z u ∧ raw z v = eff z v :=
    Filter.Eventually.and hU (hm.and ((freeze_word P h hF hm u hx).and (freeze_word P h hF hm v hx)))
  obtain ⟨B,hBs,hBo,h₀⟩ := mem_nhds_iff.mp hN
  obtain ⟨z,hz,hn⟩ := hdense B (hBo.mem_nhds h₀)
  have hB := hBs hz
  have hM : ∀ᶠ z' in 𝓝 z, ∀ a, MapsTo ((P.withCoefficients z').effective a) I I :=
    Filter.Eventually.mono (show ∀ᶠ q in 𝓝 z, q ∈ B from hBo.mem_nhds hz) (fun q hq => (hBs hq).2.1)
  have hxI : x ∈ I := by obtain ⟨ω,rfl⟩ := hx; exact project_mem h.full_contracts h.nonneg h.lt_one ω
  have ht (w : List (Letter O C)) : ContinuousAt (fun q => eff q w) z :=
    effective_eval_tendsto P.original P.ratio P.offset hF z hM (recordedWord P x w) hxI
  have hne : eff z u ≠ eff z v := fun he => hn (hB.2.2.1.trans (he.trans hB.2.2.2.symm))
  have hN' := (show ∀ᶠ q in 𝓝 z, q ∈ B from hBo.mem_nhds hz).and (((ht u).ne_iff_eventually_ne (ht v)).mp hne)
  obtain ⟨W,hWs,hWo,hzW⟩ := mem_nhds_iff.mp hN'
  refine ⟨W,hWo,⟨z,hzW⟩,fun q hq => (hBs (hWs hq).1).1,fun q hq => ?_⟩
  have hq' := hBs (hWs hq).1
  exact fun he => (hWs hq).2 (hq'.2.2.1.symm.trans (he.trans hq'.2.2.2))

/-- A marked first raw copy and a different raw copy or the unchanged reset
are distinct effective tags. This gives dense separation of the two raw words. -/
private theorem marked_dense {O C J : Type*} [Fintype J] (P : Model O C J)
    {α b β : ℝ} (h : P.Valid b) (hr : 0 ≤ P.ratio) (hr₃ : P.ratio < 1/3) (hβ : β < 1)
    (hF : ∀ i, ContinuousOn (P.original i) I)
    (hc : ∀ᶠ z in 𝓝 P.translation, Contracts (P.withCoefficients z).effective β)
    (hreg : ∀ᶠ z in 𝓝 P.translation, ∀ i, RegularBranch α ((P.withCoefficients z).raw i))
    (p w q : List (Letter O C)) (c : C) (a : Letter O C) (ha : a = .reset ∨ ∃ c' ≠ c, a = .tag c')
    {x : ℝ} (hx : x ∈ P.attractor) (hact : P.mark (wordMap P.raw w x) ≠ none)
    (U : Set (J × C → ℝ)) (hU : U ∈ 𝓝 P.translation) :
    ∃ z ∈ U, wordMap (P.withCoefficients z).raw (p ++ .tag c :: w) x ≠
      wordMap (P.withCoefficients z).raw (p ++ a :: q) x := by
  classical
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hact
  let e := (j,c)
  let a' := P.label (wordMap P.raw q x) a
  have ha' : a' = .reset ∨ ∃ k ≠ e, a' = .tag k := by
    rcases ha with rfl|⟨c',hne,rfl⟩
    · exact Or.inl rfl
    · cases hmark : P.mark (wordMap P.raw q x) with
      | none => exact Or.inl (by simp [a',Model.label,hmark])
      | some k => exact Or.inr ⟨(k,c'),fun he => hne (congrArg Prod.snd he),by simp [a',Model.label,hmark]⟩
  have hfirst : recordedWord P x (.tag c::w) = .tag e :: recordedWord P x w := by
    simp [recordedWord,Model.label,hj,e]
  have hm := hc.mono fun _ hz => hz.maps
  let U' := {z | z ∈ U ∧ (∀ i, RegularBranch α ((P.withCoefficients z).raw i)) ∧
    wordMap (P.withCoefficients z).raw (.tag c::w) x =
      wordMap (P.withCoefficients z).effective (recordedWord P x (.tag c::w)) x ∧
    wordMap (P.withCoefficients z).raw (a::q) x =
      wordMap (P.withCoefficients z).effective (recordedWord P x (a::q)) x}
  have hU' : U' ∈ 𝓝 P.translation := Filter.Eventually.and hU (hreg.and
    ((freeze_word P h hF hm _ hx).and (freeze_word P h hF hm _ hx)))
  have hxI : x ∈ I := by obtain ⟨ω,rfl⟩ := hx; exact project_mem h.full_contracts h.nonneg h.lt_one ω
  obtain ⟨z,hz,hne⟩ := tagged_dense P.original hr hr₃ hβ P.translation hc e a' ha'
    (recordedWord P x w) (recordedWord P x q) hxI hU'
  refine ⟨z,hz.1,?_⟩
  rw [wordMap_append,wordMap_append]
  intro H
  have he := WordSeparation.word_injective hz.2.1 p (IntervalGeometry.word_mapsTo hz.2.1 _ hxI)
    (IntervalGeometry.word_mapsTo hz.2.1 _ hxI) H
  apply hne
  rw [← hfirst]
  exact hz.2.2.1.symm.trans (he.trans hz.2.2.2)

/-- Prepare at most one physical input for a gate. At every later frozen model
with the same raw maps, marking that input gives an open set of separating
translations inside any prescribed neighbourhood. -/
theorem realize_request {O C : Type*} {g : Letter O C → ℝ → ℝ} {S : Set ℝ}
    {u v : List (Letter O C)} (R : Request g S u v) :
    ∃ input : Option ℝ,
      (∀ y, input = some y → (∃ w : List (Letter O C), ∃ x ∈ S, y = wordMap g w x) ∧
        ∀ q : List (Letter O C), q ≠ [] → wordMap g q y ≠ y) ∧
      ∀ {J : Type*} [Fintype J] (P : Model O C J) (α b β : ℝ), P.raw = g → S ⊆ P.attractor →
        P.Valid b → 0 ≤ P.ratio → P.ratio < 1/3 → β < 1 → (∀ i, ContinuousOn (P.original i) I) →
        (∀ᶠ z in 𝓝 P.translation, Contracts (P.withCoefficients z).effective β) →
        (∀ᶠ z in 𝓝 P.translation, ∀ i, RegularBranch α ((P.withCoefficients z).raw i)) →
        (∀ y, input = some y → P.mark y ≠ none) →
        ∀ U ∈ 𝓝 P.translation, ∃ x ∈ S, ∃ W : Set (J × C → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
          ∀ z ∈ W, wordMap (P.withCoefficients z).raw u x ≠ wordMap (P.withCoefficients z).raw v x := by
  cases R with
  | separated x hx hne =>
    refine ⟨none,by simp,?_⟩
    intro J hJ P α b β he hS hv _ _ _ hF hc _ _ U hU
    have hm := hc.mono fun _ hz => hz.maps
    refine ⟨x,hx,separating_open_of_dense P hv hF hm u v (hS hx) ?_ hU⟩
    intro B hB
    exact ⟨_,mem_of_mem_nhds hB,by change wordMap P.raw u x ≠ wordMap P.raw v x; simpa only [he]⟩
  | mark p w q c a ha huv x hx hx' =>
    refine ⟨some (wordMap g w x),?_,?_⟩
    · intro y hy
      cases hy
      exact ⟨⟨w,x,hx,rfl⟩,hx'⟩
    · intro J hJ P α b β he hS hv hr hr₃ hβ hF hc hreg hmark U hU
      have hm := hc.mono fun _ hz => hz.maps
      refine ⟨x,hx,separating_open_of_dense P hv hF hm u v (hS hx) ?_ hU⟩
      intro B hB
      obtain ⟨z,hz,hn⟩ := marked_dense P hv hr hr₃ hβ hF hc hreg p w q c a ha (hS hx)
        (by rw [he]; exact hmark _ rfl) B hB
      rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨z,hz,hn⟩
      · exact ⟨z,hz,Ne.symm hn⟩

end SmoothDimensionDrop.PhysicalSeparation
