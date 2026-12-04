module

public import SmoothDimensionDrop.BlockGeometry
public import SmoothDimensionDrop.IntervalGeometry
public import SmoothDimensionDrop.RecordedDynamics

@[expose] public section

/-!
# The finite physical stage and its recorded addresses

The full letters are the original map `seed`, the unchanged gap map, and a perturbed copy.
The tag of an effective letter records both the plateau and which copy was applied.
-/

namespace SmoothDimensionDrop.RecordedStage

open Set Filter Topology BlockGeometry RecordedPressure

instance {E : Type*} : TopologicalSpace (Letter E) := ⊥
instance {E : Type*} : DiscreteTopology (Letter E) := ⟨rfl⟩
instance {E : Type*} : MeasurableSpace (Letter E) := ⊤

theorem seed_regular : RegularBranch 1 seed :=
  IntervalGeometry.affine_regular (by norm_num) (by norm_num)
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Translations do not change the differences of the values of word maps. -/
theorem wordMap_branch_sub {E : Type*} {r : ℝ} (z z' : E → ℝ) (w : List (Letter E)) (x y : ℝ) :
    wordMap (branch r z) w x - wordMap (branch r z) w y =
      wordMap (branch r z') w x - wordMap (branch r z') w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordMap_cons, Function.comp_apply]
    cases a
    · simp only [branch, seed]; linear_combination 1/3 * ih
    all_goals simp only [branch]; linear_combination r * ih

/-- Translations do not change the Lipschitz constants of word maps. -/
theorem intervalLip_branch {E : Type*} {r : ℝ} (z z' : E → ℝ) (w : List (Letter E)) :
    intervalLip (wordMap (branch r z) w) = intervalLip (wordMap (branch r z') w) := by
  simp only [intervalLip, wordMap_branch_sub z z' w]

/-- The word maps of the branches are affine. Their slope, the Lipschitz constant on `I`, lies
between `r ^ |w|` and `(1/3) ^ |w|`. -/
theorem wordMap_branch_affine {E : Type*} {r : ℝ} (hr : 0 ≤ r) (hr3 : r ≤ 1/3) (z : E → ℝ)
    (w : List (Letter E)) :
    r ^ w.length ≤ intervalLip (wordMap (branch r z) w) ∧
      intervalLip (wordMap (branch r z) w) ≤ (1/3) ^ w.length ∧
      ∀ x y, |wordMap (branch r z) w x - wordMap (branch r z) w y| =
        intervalLip (wordMap (branch r z) w) * |x - y| := by
  obtain ⟨s, hs, hs1, H⟩ : ∃ s, r ^ w.length ≤ s ∧ s ≤ (1/3) ^ w.length ∧ ∀ x y,
      wordMap (branch r z) w x - wordMap (branch r z) w y = s * (x - y) := by
    induction w with
    | nil => exact ⟨1, by simp, by simp, fun _ _ => (one_mul _).symm⟩
    | cons a w ih =>
      obtain ⟨s, hs, hs1, H⟩ := ih
      have h0 := (pow_nonneg hr w.length).trans hs
      simp only [wordMap_cons, Function.comp_apply, List.length_cons, pow_succ']
      cases a
      · exact ⟨1/3*s, by nlinarith, by nlinarith, fun x y => by
          simp only [branch, seed]; linear_combination 1/3 * H x y⟩
      all_goals exact ⟨r*s, mul_le_mul_of_nonneg_left hs hr, by nlinarith, fun x y => by
        simp only [branch]; linear_combination r * H x y⟩
  have h (x y : ℝ) : |wordMap (branch r z) w x - wordMap (branch r z) w y| = s * |x - y| := by
    rw [H, abs_mul, abs_of_nonneg ((pow_nonneg hr _).trans hs)]
  have h1 := IntervalGeometry.lip_bound_of_le (fun x _ y _ => (h x y).le)
    (show (1:ℝ) ∈ I by simp) (show (0:ℝ) ∈ I by simp)
  rw [h] at h1
  rw [le_antisymm (IntervalGeometry.intervalLip_le fun x _ y _ => (h x y).le) (by simpa using h1)]
  exact ⟨hs, hs1, h⟩

/-- Coefficients of the finite sums of smooth plateau perturbations of the gap map with
ratio `r`. -/
structure Model (C J : Type*) (r : ℝ) where
  cutoff : J → ℝ → ℝ
  translation : J × C → ℝ
  mark : ℝ → Option J

namespace Model

variable {C J : Type*} {r : ℝ} [Fintype J]
variable (P : Model C J r)

/-- Actual maps, including the cutoffs on the whole working interval. -/
noncomputable def raw : Letter C → ℝ → ℝ
  | .old, x => seed x
  | .reset, x => r*x+1/6
  | .tag c, x => r*x+1/6 + ∑ j, P.translation (j,c) * P.cutoff j x

/-- The effective maps in the notation used in the lower-dimension argument. -/
noncomputable def effective : Letter (J × C) → ℝ → ℝ :=
  branch r P.translation

/-- The physical attractor, parametrised by all full addresses. -/
noncomputable def attractor : Set ℝ := range (project P.raw)

open Classical in
/-- At each attractor point a fixed neighbourhood remembers the same marker, and
all cutoffs there take the matching values zero or one. -/
structure Valid (b : ℝ) : Prop where
  lt_one : b < 1
  full_contracts : Contracts P.raw b
  recorded_contracts : Contracts P.effective b
  flat : ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, P.mark y = P.mark x ∧
    ∀ j, P.cutoff j y = (if P.mark x = some j then 1 else 0)

variable {P} in
theorem Valid.nonneg {b : ℝ} (h : P.Valid b) : 0 ≤ b := by
  simpa using (abs_nonneg _).trans
    (h.full_contracts.bound .reset 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩)

/-- The symbol written when a full letter is applied to a physical input. -/
def label (x : ℝ) : Letter C → Letter (J×C)
  | .old => .old
  | .reset => .reset
  | .tag c => match P.mark x with
    | none => .reset
    | some j => .tag (j,c)

/-- The full address is read from the outside, with the projection of its subsequent
tail providing the input to the branch at the current position. -/
noncomputable def address (ω : ℕ → Letter C) (n : ℕ) : Letter (J×C) :=
  P.label (project P.raw (drop (n+1) ω)) (ω n)

/-- The recorded shift. -/
noncomputable def language : Set (ℕ → Letter (J×C)) := range P.address

theorem address_drop (ω : ℕ → Letter C) (n : ℕ) :
    P.address (drop n ω) = drop n (P.address ω) := by
  funext i
  simp only [address,drop]
  congr 2
  exact funext fun j => congrArg ω (by omega)

theorem raw_eq_effective {b : ℝ} (h : P.Valid b) {x : ℝ} (hx : x ∈ P.attractor)
    (a : Letter C) : P.raw a x = P.effective (P.label x a) x := by
  classical
  obtain ⟨_,hflat⟩ := mem_of_mem_nhds (h.flat x hx)
  cases a <;> cases hm : P.mark x <;> simp [raw,effective,branch,label,hm,hflat]

theorem project_address {b : ℝ} (h : P.Valid b) (ω : ℕ → Letter C) :
    project P.raw ω = project P.effective (P.address ω) := by
  have h1 (y : ℕ → Letter C) := project_mem h.full_contracts h.nonneg h.lt_one y
  have h2 (y : ℕ → Letter (J×C)) := project_mem h.recorded_contracts h.nonneg h.lt_one y
  have hdist (n : ℕ) (y : ℕ → Letter C) :
      |project P.raw y - project P.effective (P.address y)| ≤ b^n := by
    induction n generalizing y with
    | zero => simpa using abs_sub_le_of_nonneg_of_le (h1 y).1 (h1 y).2 (h2 _).1 (h2 _).2
    | succ n ih =>
      rw [project_rec h.full_contracts h.nonneg h.lt_one y,
        project_rec h.recorded_contracts h.nonneg h.lt_one (P.address y),
        raw_eq_effective P h (show project P.raw (shift y) ∈ P.attractor from ⟨_,rfl⟩)]
      exact (h.recorded_contracts.bound _ _ (h1 _) _ (h2 _)).trans
        ((mul_le_mul_of_nonneg_left (ih _) h.nonneg).trans_eq (pow_succ' b n).symm)
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one)
    (Eventually.of_forall fun n => hdist n ω)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

variable {A : Type*}

/-- Projected points with the same first letters are close at the corresponding scale. -/
theorem project_distance_of_prefix {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (h1 : b < 1) (n : ℕ) (v w : ℕ → A)
    (he : ∀ i : Fin n, v i = w i) : |project g v - project g w| ≤ b^n := by
  induction n generalizing v w with
  | zero =>
    simpa using abs_sub_le_of_nonneg_of_le (project_mem hg hb h1 v).1 (project_mem hg hb h1 v).2
      (project_mem hg hb h1 w).1 (project_mem hg hb h1 w).2
  | succ n ih =>
    rw [project_rec hg hb h1 v,project_rec hg hb h1 w,show v 0 = w 0 from he 0]
    exact (hg.bound _ _ (project_mem hg hb h1 _) _ (project_mem hg hb h1 _)).trans
      ((mul_le_mul_of_nonneg_left (ih (shift v) (shift w) (fun i => he i.succ)) hb).trans_eq
        (pow_succ' b n).symm)

/-- Continuity of the canonical interval coding on symbolic space. -/
theorem continuous_project [TopologicalSpace A] [DiscreteTopology A] {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (h1 : b < 1) : Continuous (project g) := by
  refine continuous_iff_continuousAt.mpr fun ω => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε h1
  filter_upwards [Filter.eventually_all.mpr fun i : Fin n => (continuous_apply (i:ℕ)).continuousAt
    (isOpen_discrete ({ω i}:Set A) |>.mem_nhds rfl)] with τ hτ
  exact (project_distance_of_prefix hg hb h1 n τ ω hτ).trans_lt hn

theorem compact_attractor [Fintype C] {b : ℝ} (h : P.Valid b) :
    IsCompact P.attractor := isCompact_range (continuous_project h.full_contracts h.nonneg h.lt_one)

theorem continuous_address {b : ℝ} (h : P.Valid b) : Continuous P.address := by
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun ω => ?_
  have hsym : ∀ᶠ τ : ℕ → Letter C in 𝓝 ω, τ n = ω n :=
    (continuous_apply n).continuousAt ((isOpen_discrete ({ω n}:Set (Letter C))).mem_nhds rfl)
  have htail : Continuous (fun τ : ℕ → Letter C => project P.raw (drop (n+1) τ)) :=
    (continuous_project h.full_contracts h.nonneg h.lt_one).comp
      (continuous_pi fun j => continuous_apply (j+(n+1)))
  have hmark := htail.continuousAt.eventually (h.flat (project P.raw (drop (n+1) ω)) ⟨_,rfl⟩)
  apply (continuousAt_congr (g := fun _ => P.address ω n) ?_).mpr continuousAt_const
  filter_upwards [hsym,hmark] with τ hτ hm
  simp only [address,hτ]
  cases ω n <;> simp [label,hm.1]

open Classical in
/-- Add one cutoff, initially with zero translations for all copies. The former
pieces acquire indices `some j`; the new piece has index `none`. -/
noncomputable def openOne (W : Set ℝ) (χ : ℝ → ℝ) : Model C (Option J) r where
  cutoff := fun j => j.elim χ P.cutoff
  translation := fun p => p.1.elim 0 (fun j => P.translation (j,p.2))
  mark := fun x => match P.mark x with
    | some j => some (some j)
    | none => if x ∈ W then some none else none

def erase : Letter (Option J × C) → Letter (J×C)
  | .old => .old
  | .reset => .reset
  | .tag (none,_) => .reset
  | .tag (some j,c) => .tag (j,c)

def keep : Letter (J × C) → Letter (Option J×C)
  | .old => .old
  | .reset => .reset
  | .tag (j,c) => .tag (some j,c)

theorem openOne_raw (W : Set ℝ) (χ : ℝ → ℝ) : (P.openOne W χ).raw = P.raw := by
  funext a x
  cases a <;> simp [raw,openOne,Fintype.sum_option,Option.elim]

omit [Fintype J] in
theorem openOne_effective (W : Set ℝ) (χ : ℝ → ℝ) (a : Letter (Option J×C)) :
    (P.openOne W χ).effective a = P.effective (erase a) := by
  rcases a with _|_|⟨_|j,c⟩ <;> funext x <;> simp [effective,branch,openOne,erase,Option.elim]

theorem erase_address (W : Set ℝ) (χ : ℝ → ℝ) (ω : ℕ → Letter C) :
    erase ∘ (P.openOne W χ).address ω = P.address ω := by
  funext i
  simp only [address,Function.comp_apply,openOne_raw]
  generalize project P.raw (drop (i+1) ω) = x
  cases ω i <;> cases e : P.mark x <;> by_cases h : x ∈ W <;> simp [openOne,label,e,h,erase]

/-- The new cutoff and its marker take the prescribed plateau values near the
whole old attractor. These conditions hold for the cutoffs of a new clopen piece. -/
theorem valid_openOne (W : Set ℝ) (χ : ℝ → ℝ) {b : ℝ} (h : P.Valid b)
    (hinactive : ∀ x ∈ P.attractor, x ∈ W → P.mark x = none)
    (hχ : ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W ↔ x ∈ W) ∧ χ y = W.indicator 1 x) :
    (P.openOne W χ).Valid b := by
  classical
  refine ⟨h.lt_one,by rw [openOne_raw]; exact h.full_contracts,
    ⟨fun a => by rw [openOne_effective]; exact h.recorded_contracts.maps _,
      fun a => by rw [openOne_effective]; exact h.recorded_contracts.bound _⟩,fun x hx => ?_⟩
  rw [attractor,openOne_raw] at hx
  filter_upwards [h.flat x hx,hχ x hx] with y hy hc
  have hxW : P.mark x ≠ none → x ∉ W := fun hm hh => hm (hinactive x hx hh)
  refine ⟨?_,?_⟩
  · cases hm : P.mark x <;> by_cases hW : x ∈ W <;> simp_all [openOne]
  · rintro (_|j) <;> cases hm : P.mark x <;> by_cases hW : x ∈ W <;> simp_all [openOne,Option.elim]

theorem erase_fibre [Fintype C] [DecidableEq J] [DecidableEq C] (a : Letter (J×C)) :
    (Finset.univ.filter fun b : Letter (Option J×C) => erase b = a).card ≤ 1+Fintype.card C := by
  let extra := Finset.univ.image fun c : C => (Letter.tag (none,c) : Letter (Option J×C))
  have hsub : (Finset.univ.filter fun b : Letter (Option J×C) => erase b = a) ⊆
      insert (keep a) extra := by
    intro b hb
    rw [← (Finset.mem_filter.mp hb).2]
    rcases b with _|_|⟨_|j,c⟩ <;> simp [keep,erase,extra]
  have he : extra.card ≤ Fintype.card C := Finset.card_image_le.trans_eq Finset.card_univ
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans (by omega))

theorem project_effective_mem {b : ℝ} (h : P.Valid b) {v : ℕ → Letter (J×C)}
    (hv : v ∈ P.language) : project P.effective v ∈ P.attractor :=
  let ⟨ω,hω⟩ := hv; hω ▸ ⟨ω,P.project_address h ω⟩

/-- The stage pressure sums use the same effective interval maps as the subsequent
separation and energy estimates. -/
noncomputable def partition [Fintype C] (q : ℝ) (n : ℕ) : ℝ :=
  part P.language (fun w => intervalLip (wordMap P.effective w) ^ q) n

theorem isAttractor [Fintype C] {b : ℝ} (h : P.Valid b) :
    IsAttractor P.raw P.attractor := by
  have hrec := project_rec h.full_contracts h.nonneg h.lt_one
  refine ⟨⟨_,fun _ => .reset,rfl⟩,P.compact_attractor h,?_,Set.ext fun x => ⟨?_,fun hx => ?_⟩⟩
  · rintro x ⟨ω,rfl⟩
    exact project_mem h.full_contracts h.nonneg h.lt_one ω
  · rintro ⟨ω,rfl⟩
    exact Set.mem_iUnion.mpr ⟨ω 0,_,⟨shift ω,rfl⟩,(hrec ω).symm⟩
  · obtain ⟨i,y,⟨ω,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨RecordedDynamics.prepend i ω,hrec _⟩

theorem one_piece_partition [Fintype C] {b : ℝ} (h : P.Valid b)
    (W : Set ℝ) (χ : ℝ → ℝ) (hon : IsCompact (P.attractor ∩ W))
    (hoff : IsCompact (P.attractor \ W)) (L : ℕ) (hL : 0<L)
    (hret : ∀ w : List (Letter C), 0 < w.length → w.length < L →
      ∀ x ∈ P.attractor, x ∈ W → wordMap P.raw w x ∉ W) (q : ℝ) :
    ∃ k : ℕ, ∀ n : ℕ, (P.openOne W χ).partition q n ≤
      ((1+Fintype.card C : ℕ):ℝ) ^ (1+n/L+k) * P.partition q n := by
  classical
  let A := P.language ∩ project P.effective ⁻¹' (P.attractor ∩ W)
  let B := P.language ∩ project P.effective ⁻¹' (P.attractor \ W)
  have hc := continuous_project h.recorded_contracts h.nonneg h.lt_one
  obtain ⟨k,hk⟩ := exists_finite_lookahead A B
    ((isCompact_range (continuous_address P h)).inter_right (hon.isClosed.preimage hc))
    ((isCompact_range (continuous_address P h)).inter_right (hoff.isClosed.preimage hc))
    (Set.disjoint_left.mpr fun _ ha hb => hb.2.2 ha.2.2)
  let Y := (P.openOne W χ).language
  let G (x : ℕ → Letter (J×C)) (i : ℕ) := project P.effective (drop (i+1) x) ∈ W
  have hπ : ∀ y ∈ Y, erase ∘ y ∈ P.language := by
    rintro _ ⟨ω,rfl⟩
    exact ⟨ω,(erase_address P W χ ω).symm⟩
  have hforce : ∀ y ∈ Y, ∀ i, ¬G (erase ∘ y) i → y i = keep (erase (y i)) := by
    rintro _ ⟨ω,rfl⟩ i hi
    dsimp only [G] at hi
    rw [erase_address,← address_drop,← project_address P h] at hi
    simp only [address,openOne_raw]
    cases ω i <;> cases e : P.mark (project P.raw (drop (i+1) ω)) <;>
      simp [openOne,label,e,hi,keep,erase]
  have hmem (x) (hx : x ∈ P.language) (i : ℕ) : drop (i+1) x ∈ P.language :=
    let ⟨y,hy⟩ := hx; hy ▸ ⟨drop (i+1) y,address_drop P y (i+1)⟩
  have hlook (x) (hx : x ∈ P.language) (z) (hz : z ∈ P.language) (i)
      (he : ∀ j : Fin k, x (i+1+j) = z (i+1+j)) (hzw : G z i) : G x i := by_contra fun hxw => by
    obtain ⟨j,hj,hne⟩ := hk _ ⟨hmem z hz i,project_effective_mem P h (hmem z hz i),hzw⟩
      _ ⟨hmem x hx i,project_effective_mem P h (hmem x hx i),hxw⟩
    exact hne (by simpa only [drop,Nat.add_comm j] using (he ⟨j,hj⟩).symm)
  have hgap : ∀ x ∈ P.language, ∀ i j, G x i → G x j → i<j → i+L≤j := by
    rintro _ ⟨ω,rfl⟩ i j hwi hwj hij
    dsimp only [G] at hwi hwj
    rw [← address_drop,← project_address P h] at hwi hwj
    by_contra! hji
    rw [project_prefix h.full_contracts h.nonneg h.lt_one (fun l : Fin (j-i) => drop (i+1) ω l) _
      fun _ => rfl,show drop (j-i) (drop (i+1) ω) = drop (j+1) ω from
        funext fun l => congrArg ω (by omega)] at hwi
    exact hret _ (by simp; omega) (by simp; omega) _ ⟨_,rfl⟩ hwj hwi
  have hword (v : List (Letter (Option J×C))) :
      wordMap (P.openOne W χ).effective v = wordMap P.effective (v.map erase) := by
    induction v <;> simp_all [openOne_effective]
  refine ⟨k,fun n => ?_⟩
  have H := part_le_of_gates P.language Y erase keep G L k (1+Fintype.card C) hL (by omega) hπ
    erase_fibre hforce hlook hgap (fun v => intervalLip (wordMap P.effective v) ^ q)
    (fun v => Real.rpow_nonneg (IntervalGeometry.intervalLip_nonneg _) _) n
  simpa [partition,Y,hword] using H

theorem address_prepend (a : Letter C) (ω : ℕ → Letter C) :
    P.address (RecordedDynamics.prepend a ω) =
      RecordedDynamics.prepend (P.label (project P.raw ω) a) (P.address ω) := by
  funext n
  cases n <;> rfl

theorem raw_mem {b : ℝ} (h : P.Valid b) (a : Letter C) {x : ℝ} (hx : x ∈ P.attractor) :
    P.raw a x ∈ P.attractor :=
  let ⟨ω,hω⟩ := hx
  hω ▸ ⟨RecordedDynamics.prepend a ω,project_rec h.full_contracts h.nonneg h.lt_one _⟩

/-- A full branch as a self-map of the attractor. -/
noncomputable def rawOn {b : ℝ} (h : P.Valid b) (a : Letter C) (x : P.attractor) :
    P.attractor := ⟨P.raw a x,P.raw_mem h a x.2⟩

/-- An effective letter is evaluated on the attractor if possible. Only realised
letters enter the decoder, and there the default is never needed. -/
noncomputable def step (x : P.attractor) (a : Letter (J×C)) : P.attractor := by
  classical exact if hy : P.effective a x ∈ P.attractor then ⟨_,hy⟩ else x

theorem step_label {b : ℝ} (h : P.Valid b) (x : P.attractor) (a : Letter C) :
    ((P.step x (P.label x a) : P.attractor) : ℝ) = P.raw a x := by
  have he := (P.raw_eq_effective h x.2 a).symm
  have hm : P.effective (P.label x a) x ∈ P.attractor := he ▸ P.raw_mem h a x.2
  simp only [step,dite_eq_left hm]
  exact he

theorem record_length {A B X : Type*} (label : X → A → B) (step : X → B → X)
    (x : X) (v : List A) : (record label step x v).length = v.length := by
  induction v generalizing x <;> simp_all [record]

theorem ofFn_foldr_prepend {A : Type*} (v : List A) (ω : ℕ → A) {n : ℕ} (hn : v.length = n) :
    List.ofFn (fun i : Fin n => v.foldr RecordedDynamics.prepend ω i) = v := by
  subst hn
  induction v with
  | nil => rfl
  | cons a v ih => exact List.ofFn_succ.trans (congrArg _ ih)

open Classical in
/-- The same recorded language written in the order in which maps are applied. -/
noncomputable def appliedWords [Fintype C] (n : ℕ) : Finset (List (Letter (J×C))) :=
  (prefixes P.language n).image (fun u => (List.ofFn u).reverse)

theorem record_mem_applied [Fintype C] {b : ℝ} (h : P.Valid b) (n : ℕ) (x : P.attractor)
    (w : Fin n → Letter C) :
    record (fun (y : P.attractor) a => P.label y a) P.step x (List.ofFn w) ∈ P.appliedWords n := by
  classical
  have H (v : List (Letter C)) (ω : ℕ → Letter C) : ∃ τ : ℕ → Letter C, P.address τ =
      (record (fun (x : P.attractor) a => P.label x a) P.step
        ⟨project P.raw ω,⟨ω,rfl⟩⟩ v).reverse.foldr RecordedDynamics.prepend (P.address ω) := by
    induction v generalizing ω with
    | nil => exact ⟨ω,rfl⟩
    | cons a v ih =>
      let τ := RecordedDynamics.prepend a ω
      obtain ⟨y,hy⟩ := ih τ
      refine ⟨y,?_⟩
      have he : P.step ⟨project P.raw ω,⟨ω,rfl⟩⟩ (P.label (project P.raw ω) a) =
          ⟨project P.raw τ,⟨τ,rfl⟩⟩ := Subtype.ext ((P.step_label h _ _).trans
            (project_rec h.full_contracts h.nonneg h.lt_one τ).symm)
      simp only [record,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,he]
      rw [hy,P.address_prepend]
  obtain ⟨x,⟨ω,rfl⟩⟩ := x
  obtain ⟨τ,hτ⟩ := H (List.ofFn w) ω
  refine Finset.mem_image.mpr ⟨fun j => P.address τ j,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.address τ,⟨τ,rfl⟩,fun _ => rfl⟩,?_⟩
  rw [List.reverse_eq_iff,hτ]
  exact ofFn_foldr_prepend _ _ (by simp [record_length])

theorem sum_applied [Fintype C] (n : ℕ) (weight : List (Letter (J×C)) → ℝ) :
    ∑ y ∈ P.appliedWords n, weight y.reverse = part P.language weight n := by
  classical
  rw [part_eq_sum_prefixes,appliedWords,Finset.sum_image]
  · simp
  · intro u _ v _ h
    exact List.ofFn_injective (by simpa using congrArg List.reverse h)

/-- Only the unmarked input has several meanings for the symbol `reset`. -/
noncomputable def ambiguous (x : P.attractor) (a : Letter (J×C)) : Bool := by
  classical exact decide (P.mark x = none ∧ a = .reset)

theorem label_fibre [Fintype C] [DecidableEq C] [DecidableEq J] (x : P.attractor)
    (a : Letter (J×C)) : (Finset.univ.filter fun b : Letter C => P.label x b = a).card ≤
      if P.ambiguous x a then 1+Fintype.card C else 1 := by
  by_cases ha : P.mark x = none ∧ a = .reset
  · have hh : P.ambiguous x a = true := by simp [ambiguous,ha]
    let E := Finset.univ.image (fun c : C => (Letter.tag c : Letter C))
    have hs : (Finset.univ.filter fun b : Letter C => P.label x b = a) ⊆ insert .reset E := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      rcases i with _|_|c <;> simp_all [label,E]
    have he : E.card ≤ Fintype.card C := Finset.card_image_le.trans_eq Finset.card_univ
    simp only [hh,ite_true]
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by omega))
  · simp only [ambiguous,ha,decide_false,Bool.false_eq_true,ite_false]
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [Finset.mem_filter] at hi hj
    cases hm : P.mark x <;> cases i <;> cases j <;> cases a <;> simp_all [label]
    exact congrArg Prod.snd (hi.trans hj.symm)

theorem rawOn_lipschitz [Fintype C] {b : ℝ} (h : P.Valid b) (a : Letter C) :
    LipschitzWith ⟨b,h.nonneg⟩ (P.rawOn h a) :=
  LipschitzWith.of_dist_le_mul fun x y => h.full_contracts.bound a x
    ((P.isAttractor h).subset_I x.2) y ((P.isAttractor h).subset_I y.2)

theorem open_unmarked {b : ℝ} (h : P.Valid b) :
    IsOpen {x : P.attractor | P.mark x = none} := isOpen_iff_mem_nhds.mpr fun x hx => by
  filter_upwards [continuous_subtype_val.continuousAt.eventually (h.flat (x:ℝ) x.2)] with y hy
  exact hy.1.trans hx

end Model

end SmoothDimensionDrop.RecordedStage
