module

public import SmoothDimensionDrop.StageStability
public import SmoothDimensionDrop.WordSeparation

@[expose] public section

/-! Finite word witnesses in the parameter neighbourhood of a marked stage. -/

namespace SmoothDimensionDrop.PhysicalSeparation

open Set Filter Topology
open BlockGeometry

/-- After cancellation, only a first difference between two copies can
require an additional marked point. -/
inductive Request {C : Type*} (g : Letter C → ℝ → ℝ)
    (S : Set ℝ) (u v : List (Letter C)) : Prop
  | separated (x : ℝ) (hx : x ∈ S) (hne : wordMap g u x ≠ wordMap g v x)
  | mark (p w q : List (Letter C)) (c : C) (a : Letter C)
      (ha : a = .reset ∨ ∃ c' ≠ c, a = .tag c')
      (huv : (u = p ++ .tag c :: w ∧ v = p ++ a :: q) ∨
             (v = p ++ .tag c :: w ∧ u = p ++ a :: q))
      (x : ℝ) (hx : x ∈ S)
      (hfree : ∀ s : List (Letter C), s ≠ [] → wordMap g s (wordMap g w x) ≠ wordMap g w x)

/-- Choose the point to mark before constructing the finite collection of
gates. Its input avoids fixed points of every nonempty word. -/
theorem prepare {C : Type*} [Fintype C] {g : Letter C → ℝ → ℝ} {S : Set ℝ}
    (hg : ∀ i, RegularBranch 1 (g i)) (hSI : S ⊆ I) (hS : ¬ S.Countable) (hold : g .old = seed)
    (hcopy : ∀ a, a ≠ .old → MapsTo (g a) I gap) (u v : List (Letter C)) (hne : u ≠ v) :
    Request g S u v := by
  obtain ⟨p,l,k,hu,hv,hd⟩ := Words.exists_common_prefix u v
  have hlk : l ≠ k := fun h => hne (hu.trans ((congrArg (p++·) h).trans hv.symm))
  obtain ⟨x,hx,hfix⟩ := WordSeparation.witness_input hg hSI hS []
  have oldWitness (h : wordMap g l x ≠ wordMap g k x) : Request g S u v := by
    apply Request.separated x hx
    rw [hu,hv,wordMap_append,wordMap_append]
    exact fun e => h (IntervalGeometry.word_injOn hg p (IntervalGeometry.word_mapsTo hg l
      (hSI hx)) (IntervalGeometry.word_mapsTo hg k (hSI hx)) e)
  have hsep (a : Letter C) (ha : a ≠ .old) (w q : List (Letter C)) :
      g .old (wordMap g w x) ≠ g a (wordMap g q x) := fun he => by
    have h1 := IntervalGeometry.word_mapsTo hg w (hSI hx)
    have h2 := hcopy a ha (IntervalGeometry.word_mapsTo hg q (hSI hx))
    rw [← he,hold,seed] at h2
    linarith [h1.1,h2.2]
  cases l with
  | nil => exact oldWitness (Ne.symm (hfix k (Ne.symm hlk)))
  | cons i w =>
    cases k with
    | nil => exact oldWitness (hfix _ (List.cons_ne_nil _ _))
    | cons j q =>
      have h := hd i j w q rfl rfl
      have mk (c : C) (a : Letter C) (w' q' : List (Letter C))
          (ha : a = .reset ∨ ∃ c' ≠ c, a = .tag c')
          (H : (u = p ++ .tag c :: w' ∧ v = p ++ a :: q') ∨
            (v = p ++ .tag c :: w' ∧ u = p ++ a :: q')) : Request g S u v := by
        obtain ⟨x,hx,hx'⟩ := WordSeparation.witness_input hg hSI hS w'
        exact .mark p w' q' c a ha H x hx hx'
      cases i <;> cases j <;> simp only [ne_eq,not_true_eq_false,reduceCtorEq,Letter.tag.injEq] at h
      case old.reset => exact oldWitness (hsep .reset (by simp) w q)
      case old.tag c => exact oldWitness (hsep (.tag c) (by simp) w q)
      case reset.old => exact oldWitness fun e => hsep .reset (by simp) q w e.symm
      case tag.old c => exact oldWitness fun e => hsep (.tag c) (by simp) q w e.symm
      case reset.tag c => exact mk c .reset q w (Or.inl rfl) (Or.inr ⟨hv,hu⟩)
      case tag.reset c => exact mk c .reset w q (Or.inl rfl) (Or.inl ⟨hu,hv⟩)
      case tag.tag c c' => exact mk c (.tag c') w q (Or.inr ⟨c',Ne.symm h,rfl⟩) (Or.inl ⟨hu,hv⟩)

open RecordedStage

/-- Record a finite word evaluated at a fixed input, reading the labels at the
points where the branches actually act. -/
noncomputable def recordedWord {C J : Type*} {r : ℝ} [Fintype J] (P : Model C J r)
    (x : ℝ) : List (Letter C) → List (Letter (J × C))
  | [] => []
  | a::w => P.label (wordMap P.raw w x) a :: recordedWord P x w

theorem effective_eval_tendsto {E : Type*} {r : ℝ} (z₀ : E → ℝ) (w : List (Letter E)) (x : ℝ) :
    ContinuousAt (fun z => wordMap (branch r z) w x) z₀ := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    cases a with
    | old => exact (ih.const_mul (1/3)).add_const (1/3)
    | reset => exact (ih.const_mul r).add_const (1/6)
    | tag e => exact ((ih.const_mul r).add_const (1/6)).add (continuous_apply e).continuousAt

/-- Flatness freezes every finite word recording on a neighbourhood in the
full translation space. -/
theorem freeze_word {C J : Type*} {r : ℝ} [Fintype C] [Fintype J] (P : Model C J r)
    {β : ℝ} (hst : ∀ᶠ z in 𝓝 P.translation, (P.withCoefficients z).Valid β)
    (w : List (Letter C)) {x : ℝ} (hx : x ∈ P.attractor) :
    ∀ᶠ z in 𝓝 P.translation, wordMap (P.withCoefficients z).raw w x =
      wordMap (P.withCoefficients z).effective (recordedWord P x w) x := by
  classical
  have h : P.Valid β := hst.self_of_nhds
  induction w with
  | nil => exact .of_forall (fun _ => rfl)
  | cons a w ih =>
    let y := wordMap P.raw w x
    have heq : wordMap P.effective (recordedWord P x w) x = y := (mem_of_mem_nhds ih).symm
    have ht : Tendsto (fun z => wordMap (P.withCoefficients z).effective (recordedWord P x w) x)
        (𝓝 P.translation) (𝓝 y) :=
      heq ▸ effective_eval_tendsto P.translation (recordedWord P x w) x
    filter_upwards [ih,ht (h.flat y ((P.isAttractor h).wordMap_mem w hx))] with z hz hflat
    let y' := wordMap (P.withCoefficients z).effective (recordedWord P x w) x
    change (P.withCoefficients z).raw a (wordMap (P.withCoefficients z).raw w x) =
      (P.withCoefficients z).effective (P.label y a) y'
    rw [hz]
    rcases a with _|_|c <;> try rfl
    change r*y'+1/6+(∑ j, z (j,c)*P.cutoff j y') = _
    have ht' : ∀ j, P.cutoff j y' = (if P.mark y = some j then 1 else 0) := hflat.2
    cases hmark : P.mark y <;>
      simp [ht',hmark,Model.label,Model.withCoefficients,Model.effective,branch]

/-- On the open set where the finite recording is frozen, word separation at
one parameter persists on an open neighbourhood of that parameter. -/
private theorem separating_open_of_dense {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
    (P : Model C J r) {β : ℝ} (hst : ∀ᶠ z in 𝓝 P.translation, (P.withCoefficients z).Valid β)
    (u v : List (Letter C)) {x : ℝ} (hx : x ∈ P.attractor)
    (hdense : ∀ B ∈ 𝓝 P.translation, ∃ z ∈ B,
      wordMap (P.withCoefficients z).raw u x ≠ wordMap (P.withCoefficients z).raw v x)
    {U : Set (J × C → ℝ)} (hU : U ∈ 𝓝 P.translation) :
    ∃ W : Set (J × C → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ z ∈ W,
      wordMap (P.withCoefficients z).raw u x ≠ wordMap (P.withCoefficients z).raw v x := by
  let eff (z : J × C → ℝ) (w : List (Letter C)) :=
    wordMap (P.withCoefficients z).effective (recordedWord P x w) x
  obtain ⟨B,hBs,hBo,h₀⟩ := mem_nhds_iff.mp (Filter.Eventually.and hU
    (hst.and ((freeze_word P hst u hx).and (freeze_word P hst v hx))))
  obtain ⟨z,hz,hn⟩ := hdense B (hBo.mem_nhds h₀)
  have ht (w : List (Letter C)) : ContinuousAt (fun q => eff q w) z :=
    effective_eval_tendsto z (recordedWord P x w) x
  have hne : eff z u ≠ eff z v := fun he => hn ((hBs hz).2.2.1.trans (he.trans (hBs hz).2.2.2.symm))
  obtain ⟨W,hWs,hWo,hzW⟩ := mem_nhds_iff.mp
    (Filter.Eventually.and (hBo.mem_nhds hz) (((ht u).ne_iff_eventually_ne (ht v)).mp hne))
  refine ⟨W,hWo,⟨z,hzW⟩,fun q hq => (hBs (hWs hq).1).1,fun q hq he => (hWs hq).2 ?_⟩
  exact (hBs (hWs hq).1).2.2.1.symm.trans (he.trans (hBs (hWs hq).1).2.2.2)

/-- Prepare at most one physical input for a gate. At every later frozen model
with the same raw maps, marking that input gives an open set of separating
translations inside any prescribed neighbourhood. -/
theorem realize_request {C : Type*} [Fintype C] {g : Letter C → ℝ → ℝ}
    {S : Set ℝ} {u v : List (Letter C)} (R : Request g S u v) :
    ∃ input : Option ℝ,
      (∀ y, input = some y → (∃ w : List (Letter C), ∃ x ∈ S, y = wordMap g w x) ∧
        ∀ q : List (Letter C), q ≠ [] → wordMap g q y ≠ y) ∧
      ∀ {J : Type*} [Fintype J] {r : ℝ} (P : Model C J r) (β : ℝ), P.raw = g → S ⊆ P.attractor →
        0 ≤ r → r < 1/3 → (∀ᶠ z in 𝓝 P.translation, (P.withCoefficients z).Valid β) →
        (∀ᶠ z in 𝓝 P.translation, ∀ i, RegularBranch 1 ((P.withCoefficients z).raw i)) →
        (∀ y, input = some y → P.mark y ≠ none) →
        ∀ U ∈ 𝓝 P.translation, ∃ x ∈ S, ∃ W : Set (J × C → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
          ∀ z ∈ W, wordMap (P.withCoefficients z).raw u x ≠
            wordMap (P.withCoefficients z).raw v x := by
  cases R with
  | separated x hx hne =>
    exact ⟨none,by simp,fun P β he hS _ _ hst _ _ U hU => ⟨x,hx,separating_open_of_dense P hst
      u v (hS hx) (fun B hB => ⟨_,mem_of_mem_nhds hB,by subst he; exact hne⟩) hU⟩⟩
  | mark p w q c a ha huv x hx hx' =>
    refine ⟨some (wordMap g w x),fun y hy => ?_,fun P β he hS hr hr₃ hst hreg hmark U hU => ?_⟩
    · cases hy
      exact ⟨⟨w,x,hx,rfl⟩,hx'⟩
    refine ⟨x,hx,separating_open_of_dense P hst u v (hS hx) (fun B hB => ?_) hU⟩
    suffices ∃ z ∈ B, wordMap (P.withCoefficients z).raw (p ++ .tag c :: w) x ≠
        wordMap (P.withCoefficients z).raw (p ++ a :: q) x by
      obtain ⟨z,hz,hn⟩ := this
      rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      exacts [⟨z,hz,hn⟩,⟨z,hz,Ne.symm hn⟩]
    have hxP := hS hx
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (show P.mark (wordMap P.raw w x) ≠ none by
      rw [he]; exact hmark _ rfl)
    let a' := P.label (wordMap P.raw q x) a
    have ha' : a' = .reset ∨ ∃ k ≠ (j,c), a' = .tag k := by
      rcases ha with rfl|⟨c',hne,rfl⟩
      · exact Or.inl rfl
      · cases hmark : P.mark (wordMap P.raw q x) <;> simp [a',Model.label,hmark,hne]
    have hxI : x ∈ I := (P.isAttractor hst.self_of_nhds).subset_I hxP
    obtain ⟨z,hz,hne⟩ := WordSeparation.tagged_dense hr hr₃ hst.self_of_nhds.lt_one
      P.translation (hst.mono fun _ hz => hz.recorded_contracts) (j,c) a' ha' (recordedWord P x w)
      (recordedWord P x q) hxI (Filter.Eventually.and hB (hreg.and
        ((freeze_word P hst (.tag c::w) hxP).and (freeze_word P hst (a::q) hxP))))
    refine ⟨z,hz.1,fun H => hne ?_⟩
    rw [wordMap_append,wordMap_append] at H
    have hfirst : recordedWord P x (.tag c::w) = .tag (j,c) :: recordedWord P x w := by
      simp [recordedWord,Model.label,hj]
    rw [← hfirst]
    exact hz.2.2.1.symm.trans ((IntervalGeometry.word_injOn hz.2.1 p
      (IntervalGeometry.word_mapsTo hz.2.1 _ hxI) (IntervalGeometry.word_mapsTo hz.2.1 _ hxI)
        H).trans hz.2.2.2)

end SmoothDimensionDrop.PhysicalSeparation
