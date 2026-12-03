module

public import SmoothDimensionDrop.RecordedDynamics
public import SmoothDimensionDrop.BlockGeometry
public import SmoothDimensionDrop.IntervalGeometry
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# The finite physical stage and its recorded addresses

The full letters are an original generator, the unchanged gap map, and a perturbed copy.
The tag of an effective letter records both the plateau and which copy was applied.
-/

namespace SmoothDimensionDrop.RecordedStage

open Set Filter Topology TopologicalSpace
open BlockGeometry RecordedPressure
open scoped ENNReal

deriving instance Fintype for BlockGeometry.Letter

instance {O E : Type*} : TopologicalSpace (Letter O E) := ⊥
instance {O E : Type*} : DiscreteTopology (Letter O E) := ⟨rfl⟩
instance {O E : Type*} : MeasurableSpace (Letter O E) := ⊤
instance {O E : Type*} : MeasurableSingletonClass (Letter O E) := ⟨fun _ => trivial⟩

/-- Coefficients of the finite sums of smooth plateau perturbations. -/
structure Model (O C J : Type*) where
  original : O → ℝ → ℝ
  ratio : ℝ
  offset : ℝ
  cutoff : J → ℝ → ℝ
  translation : J × C → ℝ
  mark : ℝ → Option J

namespace Model

variable {O C J : Type*} [Fintype J]
variable (P : Model O C J)

/-- Actual maps, including the cutoffs on the whole working interval. -/
noncomputable def raw : Letter O C → ℝ → ℝ
  | .old i, x => P.original i x
  | .reset, x => P.ratio*x+P.offset
  | .tag c, x => P.ratio*x+P.offset + ∑ j, P.translation (j,c) * P.cutoff j x

/-- The effective maps in the notation used in the lower-dimension argument. -/
def effective : Letter O (J × C) → ℝ → ℝ :=
  branch P.original P.ratio P.offset P.translation

/-- The physical attractor, parametrised by all full addresses. -/
noncomputable def attractor : Set ℝ := range (project P.raw)

open Classical in
/-- At each attractor point a fixed neighbourhood remembers the same marker, and
all cutoffs there take the matching values zero or one. -/
structure Valid (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  lt_one : b < 1
  full_contracts : Contracts P.raw b
  recorded_contracts : Contracts P.effective b
  flat : ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, P.mark y = P.mark x ∧
    ∀ j, P.cutoff j y = (if P.mark x = some j then 1 else 0)

/-- The symbol written when a full letter is applied to a physical input. -/
def label (x : ℝ) : Letter O C → Letter O (J×C)
  | .old i => .old i
  | .reset => .reset
  | .tag c => match P.mark x with
    | none => .reset
    | some j => .tag (j,c)

def drop {A : Type*} (ω : ℕ → A) (n : ℕ) (i : ℕ) : A := ω (n+i)

theorem drop_drop {A : Type*} (v : ℕ → A) (m n : ℕ) :
    drop (drop v m) n = drop v (m+n) := by
  funext i; simp [drop,Nat.add_assoc]

theorem drop_one {A : Type*} (v : ℕ → A) : drop v 1 = shift v := by
  funext i; simp [drop,shift,Nat.add_comm]

/-- The full address is read from the outside, with the projection of its subsequent
tail providing the input to the branch at the current position. -/
noncomputable def address (ω : ℕ → Letter O C) (n : ℕ) : Letter O (J×C) :=
  P.label (project P.raw (drop ω (n+1))) (ω n)

/-- The recorded shift. -/
noncomputable def language : Set (ℕ → Letter O (J×C)) := range P.address

theorem address_drop (ω : ℕ → Letter O C) (n : ℕ) :
    P.address (drop ω n) = drop (P.address ω) n := by
  funext i
  simp [address,drop_drop,drop,Nat.add_assoc]

theorem language_shift (ω : ℕ → Letter O (J×C)) (hω : ω ∈ P.language) (n : ℕ) :
    (fun j => ω (n+j)) ∈ P.language := by
  obtain ⟨y,rfl⟩ := hω
  exact ⟨drop y n,address_drop P y n⟩

theorem raw_eq_effective {b : ℝ} (h : P.Valid b) {x : ℝ} (hx : x ∈ P.attractor)
    (a : Letter O C) : P.raw a x = P.effective (P.label x a) x := by
  classical
  obtain ⟨_,hflat⟩ := mem_of_mem_nhds (h.flat x hx)
  cases a with
  | old i => rfl
  | reset => rfl
  | tag c =>
    cases hm : P.mark x with
    | none => simp [raw,effective,branch,label,hm,hflat]
    | some j => simp [raw,effective,branch,label,hm,hflat]

theorem project_address {b : ℝ} (h : P.Valid b) (ω : ℕ → Letter O C) :
    project P.raw ω = project P.effective (P.address ω) := by
  have h1 (y : ℕ → Letter O C) := project_mem h.full_contracts h.nonneg h.lt_one y
  have h2 (y : ℕ → Letter O (J×C)) := project_mem h.recorded_contracts h.nonneg h.lt_one y
  have hdist (n : ℕ) (y : ℕ → Letter O C) :
      |project P.raw y - project P.effective (P.address y)| ≤ b^n := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero,abs_le]
      constructor <;> linarith [(h1 y).1,(h1 y).2,(h2 (P.address y)).1,(h2 (P.address y)).2]
    | succ n ih =>
      have htail : shift (P.address y) = P.address (shift y) := by
        simpa [drop_one] using (address_drop P y 1).symm
      have hhead : P.address y 0 = P.label (project P.raw (shift y)) (y 0) := by
        simp [address,drop_one]
      rw [project_rec h.full_contracts h.nonneg h.lt_one y,
        project_rec h.recorded_contracts h.nonneg h.lt_one (P.address y), htail,hhead,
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
    rw [pow_zero, abs_le]
    constructor <;> linarith [(project_mem hg hb h1 v).1,(project_mem hg hb h1 v).2,
      (project_mem hg hb h1 w).1,(project_mem hg hb h1 w).2]
  | succ n ih =>
    rw [project_rec hg hb h1 v,project_rec hg hb h1 w,show v 0 = w 0 from he 0]
    exact (hg.bound _ _ (project_mem hg hb h1 _) _ (project_mem hg hb h1 _)).trans
      ((mul_le_mul_of_nonneg_left (ih (shift v) (shift w) (fun i => he i.succ)) hb).trans_eq
        (pow_succ' b n).symm)

/-- Continuity of the canonical interval coding on symbolic space. -/
theorem continuous_project [TopologicalSpace A] [DiscreteTopology A] {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (h1 : b < 1) : Continuous (project g) := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε h1
  have hpre : ∀ᶠ τ in 𝓝 ω, ∀ i : Fin n, τ i = ω i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply (i:ℕ)).continuousAt (isOpen_discrete ({ω i}:Set A) |>.mem_nhds rfl)
  filter_upwards [hpre] with τ hτ
  exact (project_distance_of_prefix hg hb h1 n τ ω hτ).trans_lt hn

theorem compact_attractor [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b) :
    IsCompact P.attractor := isCompact_range (continuous_project h.full_contracts h.nonneg h.lt_one)

theorem continuous_address {b : ℝ} (h : P.Valid b) : Continuous P.address := by
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro ω
  have hsym : ∀ᶠ τ : ℕ → Letter O C in 𝓝 ω, τ n = ω n :=
    (continuous_apply n).continuousAt ((isOpen_discrete ({ω n}:Set (Letter O C))).mem_nhds rfl)
  have htail : Continuous (fun τ : ℕ → Letter O C => project P.raw (drop τ (n+1))) :=
    (continuous_project h.full_contracts h.nonneg h.lt_one).comp
      (continuous_pi fun j => continuous_apply (n+1+j))
  have hmark := htail.continuousAt.eventually (h.flat (project P.raw (drop ω (n+1))) ⟨_,rfl⟩)
  apply (continuousAt_congr (g := fun _ => P.address ω n) ?_).mpr continuousAt_const
  filter_upwards [hsym,hmark] with τ hτ hm
  simp only [address,hτ]
  cases ω n <;> simp [label,hm.1]

theorem compact_language [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b) :
    IsCompact P.language := isCompact_range (continuous_address P h)

open Classical in
/-- Add one cutoff, initially with zero translations for all copies. The former
pieces acquire indices `some j`; the new piece has index `none`. -/
noncomputable def openOne (W : Set ℝ) (χ : ℝ → ℝ) : Model O C (Option J) where
  original := P.original
  ratio := P.ratio
  offset := P.offset
  cutoff := fun j => j.elim χ P.cutoff
  translation := fun p => p.1.elim 0 (fun j => P.translation (j,p.2))
  mark := fun x => match P.mark x with
    | some j => some (some j)
    | none => if x ∈ W then some none else none

def erase : Letter O (Option J × C) → Letter O (J×C)
  | .old i => .old i
  | .reset => .reset
  | .tag (none,_) => .reset
  | .tag (some j,c) => .tag (j,c)

def keep : Letter O (J × C) → Letter O (Option J×C)
  | .old i => .old i
  | .reset => .reset
  | .tag (j,c) => .tag (some j,c)

theorem openOne_raw (W : Set ℝ) (χ : ℝ → ℝ) : (P.openOne W χ).raw = P.raw := by
  classical
  funext a x
  cases a <;> simp [raw,openOne,Fintype.sum_option,Option.elim]

omit [Fintype J] in
theorem openOne_effective (W : Set ℝ) (χ : ℝ → ℝ) (a : Letter O (Option J×C)) :
    (P.openOne W χ).effective a = P.effective (erase a) := by
  cases a with
  | old i => rfl
  | reset => rfl
  | tag p => rcases p with ⟨_|j,c⟩ <;> funext x <;> simp [effective,branch,openOne,erase,Option.elim]

omit [Fintype J] in
theorem erase_label (W : Set ℝ) (χ : ℝ → ℝ) (x : ℝ) (a : Letter O C) :
    erase ((P.openOne W χ).label x a) = P.label x a := by
  classical
  cases a with
  | old i => rfl
  | reset => rfl
  | tag c =>
    cases e : P.mark x <;> by_cases h : x ∈ W <;> simp [openOne,label,e,h,erase]

omit [Fintype J] in
theorem label_outside (W : Set ℝ) (χ : ℝ → ℝ) (x : ℝ) (hx : x ∉ W) (a : Letter O C) :
    (P.openOne W χ).label x a = keep (P.label x a) := by
  classical
  cases a with
  | old i => rfl
  | reset => rfl
  | tag c => cases e : P.mark x <;> simp [openOne,label,e,hx,keep]

theorem erase_address (W : Set ℝ) (χ : ℝ → ℝ) (ω : ℕ → Letter O C) :
    erase ∘ (P.openOne W χ).address ω = P.address ω := by
  funext i
  simp only [address,Function.comp_apply,openOne_raw,erase_label]

/-- The new cutoff and its marker take the prescribed plateau values near the
whole old attractor. These conditions hold for the cutoffs of a new clopen piece. -/
theorem valid_openOne (W : Set ℝ) (χ : ℝ → ℝ) {b : ℝ} (h : P.Valid b)
    (hinactive : ∀ x ∈ P.attractor, x ∈ W → P.mark x = none)
    (hχ : ∀ x ∈ P.attractor, ∀ᶠ y in 𝓝 x, (y ∈ W ↔ x ∈ W) ∧ χ y = W.indicator 1 x) :
    (P.openOne W χ).Valid b := by
  classical
  refine ⟨h.nonneg,h.lt_one,by rw [openOne_raw]; exact h.full_contracts,?_,?_⟩
  · constructor
    · intro a; rw [openOne_effective]; exact h.recorded_contracts.maps _
    · intro a; rw [openOne_effective]; exact h.recorded_contracts.bound _
  · intro x hx
    change x ∈ range (project ((P.openOne W χ).raw)) at hx
    rw [openOne_raw] at hx
    filter_upwards [h.flat x hx,hχ x hx] with y hy hc
    cases hm : P.mark x with
    | none =>
      by_cases hxW : x ∈ W
      · have hyW := hc.1.mpr hxW
        refine ⟨by simp [openOne,hy.1,hm,hxW,hyW],?_⟩
        rintro (_|j) <;> simp [openOne,Option.elim,hy.2,hc.2,hm,hxW]
      · have hyW : y ∉ W := fun hyW => hxW (hc.1.mp hyW)
        refine ⟨by simp [openOne,hy.1,hm,hxW,hyW],?_⟩
        rintro (_|j) <;> simp [openOne,Option.elim,hy.2,hc.2,hm,hxW]
    | some j =>
      have hxW : x ∉ W := fun hh => by simpa [hm] using hinactive x hx hh
      refine ⟨by simp [openOne,hy.1,hm],?_⟩
      rintro (_|a) <;> simp [openOne,Option.elim,hy.2,hc.2,hm,hxW]

theorem erase_fibre [Fintype O] [Fintype C] [DecidableEq O] [DecidableEq J] [DecidableEq C]
    (a : Letter O (J×C)) :
    (Finset.univ.filter fun b : Letter O (Option J×C) => erase b = a).card ≤ 1+Fintype.card C := by
  classical
  let extra := Finset.univ.image fun c : C => (Letter.tag (none,c) : Letter O (Option J×C))
  have hsub : (Finset.univ.filter fun b : Letter O (Option J×C) => erase b = a) ⊆
      insert (keep a) extra := by
    intro b hb
    have h := (Finset.mem_filter.mp hb).2
    rw [← h]
    cases b with
    | old i => simp [keep,erase]
    | reset => simp [keep,erase]
    | tag p =>
      rcases p with ⟨_|j,c⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      · simp [keep,erase]
  have he : extra.card ≤ Fintype.card C := by simpa [extra] using
    (Finset.card_image_le (s := (Finset.univ : Finset C))
      (f := fun c : C => (Letter.tag (none,c) : Letter O (Option J×C))))
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans (by omega))

theorem project_effective_mem {b : ℝ} (h : P.Valid b) {v : ℕ → Letter O (J×C)}
    (hv : v ∈ P.language) : project P.effective v ∈ P.attractor := by
  obtain ⟨ω,rfl⟩ := hv
  exact ⟨ω,P.project_address h ω⟩

/-- A clopen subset of the physical attractor can be read in the effective language. -/
theorem gate_lookahead [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b)
    (W : Set ℝ) (hon : IsCompact (P.attractor ∩ W)) (hoff : IsCompact (P.attractor \ W)) :
    ∃ k, ∀ x ∈ P.language, ∀ y ∈ P.language, (∀ i : Fin k, x i = y i) →
      (project P.effective x ∈ W ↔ project P.effective y ∈ W) := by
  let A := P.language ∩ project P.effective ⁻¹' (P.attractor ∩ W)
  let B := P.language ∩ project P.effective ⁻¹' (P.attractor \ W)
  have hc := continuous_project h.recorded_contracts h.nonneg h.lt_one
  have hA : IsCompact A := (compact_language P h).inter_right (hon.isClosed.preimage hc)
  have hB : IsCompact B := (compact_language P h).inter_right (hoff.isClosed.preimage hc)
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2.2 ha.2.2
  obtain ⟨k,hk⟩ := exists_finite_lookahead A B hA hB hd
  refine ⟨k,fun x hx y hy he => ?_⟩
  have hsep (v w : ℕ → Letter O (J×C)) (hv : v ∈ A) (hw : w ∈ B)
      (hh : ∀ i : Fin k, v i = w i) : False := by
    obtain ⟨i,hi,hneq⟩ := hk v hv w hw
    exact hneq (hh ⟨i,hi⟩)
  constructor
  · intro hxw; by_contra hyw
    exact hsep x y ⟨hx,project_effective_mem P h hx,hxw⟩ ⟨hy,project_effective_mem P h hy,hyw⟩ he
  · intro hyw; by_contra hxw
    exact hsep y x ⟨hy,project_effective_mem P h hy,hyw⟩ ⟨hx,project_effective_mem P h hx,hxw⟩
      (fun i => (he i).symm)

theorem project_drop_word {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (h1 : b < 1) (ω : ℕ → A) (i n : ℕ) :
    project g (drop ω i) = wordMap g (List.ofFn (fun j : Fin n => ω (i+j)))
      (project g (drop ω (i+n))) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    change project g (drop ω i) = g (ω (i+(0:Fin (n+1)).val)) _
    rw [project_rec h hb h1 (drop ω i)]
    have htail : shift (drop ω i) = drop ω (i+1) := by
      funext k; simp [shift,drop]; congr 1; omega
    rw [htail,ih (i+1)]
    simp [drop,wordMap,Nat.add_comm,Nat.add_left_comm]

theorem gate_gaps {b : ℝ} (h : P.Valid b) (W : Set ℝ) (L : ℕ)
    (hret : ∀ w : List (Letter O C), 0 < w.length → w.length < L →
      ∀ x ∈ P.attractor, x ∈ W → wordMap P.raw w x ∉ W)
    (x : ℕ → Letter O (J×C)) (hx : x ∈ P.language) (i j : ℕ) (hi : i < j)
    (hwi : project P.effective (drop x (i+1)) ∈ W) (hwj : project P.effective (drop x (j+1)) ∈ W) :
    i+L ≤ j := by
  obtain ⟨ω,rfl⟩ := hx
  rw [← address_drop,← project_address P h] at hwi hwj
  by_contra! hji
  have hn : (i+1)+(j-i) = j+1 := by omega
  rw [project_drop_word h.full_contracts h.nonneg h.lt_one ω (i+1) (j-i),hn] at hwi
  exact hret _ (by simp; omega) (by simp; omega) _ ⟨_,rfl⟩ hwj hwi

/-- The stage pressure sums use the same effective interval maps as the subsequent
separation and energy estimates. -/
noncomputable def partition [Fintype O] [Fintype C] (q : ℝ) (n : ℕ) : ℝ :=
  part P.language (fun w => intervalLip (wordMap P.effective w) ^ q) n

theorem isAttractor [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b) :
    IsAttractor P.raw P.attractor := by
  refine ⟨⟨_,fun _ => .reset,rfl⟩,P.compact_attractor h,?_,?_⟩
  · rintro x ⟨ω,rfl⟩
    exact project_mem h.full_contracts h.nonneg h.lt_one ω
  · ext x
    constructor
    · rintro ⟨ω,rfl⟩
      exact Set.mem_iUnion.mpr ⟨ω 0,_,⟨shift ω,rfl⟩,(project_rec h.full_contracts h.nonneg h.lt_one ω).symm⟩
    · intro hx
      obtain ⟨i,y,⟨ω,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨RecordedDynamics.prepend i ω,project_rec h.full_contracts h.nonneg h.lt_one _⟩

omit [Fintype J] in
theorem openOne_word (W : Set ℝ) (χ : ℝ → ℝ) (v : List (Letter O (Option J×C))) :
    wordMap (P.openOne W χ).effective v = wordMap P.effective (v.map erase) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [wordMap_cons,openOne_effective,ih]

theorem one_piece_partition [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b)
    (W : Set ℝ) (χ : ℝ → ℝ) (hon : IsCompact (P.attractor ∩ W))
    (hoff : IsCompact (P.attractor \ W)) (L : ℕ) (hL : 0<L)
    (hret : ∀ w : List (Letter O C), 0 < w.length → w.length < L →
      ∀ x ∈ P.attractor, x ∈ W → wordMap P.raw w x ∉ W) :
    ∃ k : ℕ, ∀ q : ℝ, ∀ n : ℕ, (P.openOne W χ).partition q n ≤
      ((1+Fintype.card C : ℕ):ℝ) ^ (1+n/L+k) * P.partition q n := by
  classical
  obtain ⟨k,hk⟩ := P.gate_lookahead h W hon hoff
  let Y := (P.openOne W χ).language
  let G (x : ℕ → Letter O (J×C)) (i : ℕ) := project P.effective (drop x (i+1)) ∈ W
  have hπ : ∀ y ∈ Y, erase ∘ y ∈ P.language := by
    rintro _ ⟨ω,rfl⟩
    exact ⟨ω,(erase_address P W χ ω).symm⟩
  have hforce : ∀ y ∈ Y, ∀ i, ¬G (erase ∘ y) i → y i = keep (erase (y i)) := by
    rintro _ ⟨ω,rfl⟩ i hi
    dsimp only [G] at hi
    rw [erase_address,← address_drop,← project_address P h] at hi
    rw [show erase ((P.openOne W χ).address ω i) = P.address ω i from
      congrFun (erase_address P W χ ω) i]
    simp only [address,openOne_raw]
    exact label_outside P W χ _ hi _
  have hlook : ∀ x ∈ P.language, ∀ z ∈ P.language, ∀ i,
      (∀ j : Fin k, x (i+1+j) = z (i+1+j)) → (G x i ↔ G z i) :=
    fun x hx z hz i he => hk _ (P.language_shift x hx _) _ (P.language_shift z hz _) he
  have hgap : ∀ x ∈ P.language, ∀ i j, G x i → G x j → i<j → i+L≤j :=
    fun x hx i j hi hj hij => P.gate_gaps h W L hret x hx i j hij hi hj
  refine ⟨k,fun q n => ?_⟩
  let w := fun v => intervalLip (wordMap P.effective v) ^ q
  have hw (v) : 0 ≤ w v := by
    apply Real.rpow_nonneg _ _
    unfold intervalLip
    apply Real.sSup_nonneg
    rintro a ⟨x,_,y,_,_,rfl⟩
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  have H := part_le_of_prefixFibre P.language Y erase hπ w hw n ((1+Fintype.card C)^(1+n/L+k))
    (fun u hu => prefixFibre_card_le P.language Y erase keep G L k (1+Fintype.card C)
      hL (by omega) hπ erase_fibre hforce hlook hgap u hu)
  simpa [partition,Y,w,openOne_word] using H

/-- Prefix a finite word, in the outermost-first convention of the interval maps. -/
def prependWord {A : Type*} (v : List A) (ω : ℕ → A) : ℕ → A :=
  v.foldr RecordedDynamics.prepend ω

theorem prependWord_append {A : Type*} (v w : List A) (ω : ℕ → A) :
    prependWord (v++w) ω = prependWord v (prependWord w ω) := by simp [prependWord]

theorem prependWord_prefix {A : Type*} (v : List A) (ω : ℕ → A) (i : Fin v.length) :
    prependWord v ω i = v.get i := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons a v ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

theorem project_prepend {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (h1 : b < 1) (a : A) (ω : ℕ → A) :
    project g (RecordedDynamics.prepend a ω) = g a (project g ω) := project_rec h hb h1 _

theorem address_prepend (a : Letter O C) (ω : ℕ → Letter O C) :
    P.address (RecordedDynamics.prepend a ω) =
      RecordedDynamics.prepend (P.label (project P.raw ω) a) (P.address ω) := by
  funext n
  cases n with
  | zero =>
    have he : drop (RecordedDynamics.prepend a ω) 1 = ω := by
      funext i; simp [drop,Nat.one_add,RecordedDynamics.prepend]
    simp [address,he,RecordedDynamics.prepend]
  | succ i =>
    have he : drop (RecordedDynamics.prepend a ω) (i+1+1) = drop ω (i+1) := by
      funext j; simp only [drop]; rw [show i+1+1+j = (i+1+j)+1 by omega]; rfl
    simp [address,he,RecordedDynamics.prepend]

theorem raw_mem {b : ℝ} (h : P.Valid b) (a : Letter O C) {x : ℝ} (hx : x ∈ P.attractor) :
    P.raw a x ∈ P.attractor := by
  obtain ⟨ω,rfl⟩ := hx
  exact ⟨RecordedDynamics.prepend a ω,project_prepend h.full_contracts h.nonneg h.lt_one a ω⟩

/-- Use a single specified original branch and all copies in the uniform-word count. -/
def subletter (i₀ : O) : Letter Unit C → Letter O C
  | .old _ => .old i₀
  | .reset => .reset
  | .tag c => .tag c

noncomputable def subbranch {b : ℝ} (h : P.Valid b) (i₀ : O) (a : Letter Unit C)
    (x : P.attractor) : P.attractor := ⟨P.raw (subletter i₀ a) x,P.raw_mem h _ x.2⟩

/-- An effective letter is evaluated on the attractor if possible. Only realised
letters enter the decoder, and there the default is never needed. -/
noncomputable def step (x : P.attractor) (a : Letter O (J×C)) : P.attractor := by
  classical exact if hy : P.effective a x ∈ P.attractor then ⟨_,hy⟩ else x

theorem step_label {b : ℝ} (h : P.Valid b) (x : P.attractor) (a : Letter O C) :
    ((P.step x (P.label x a) : P.attractor) : ℝ) = P.raw a x := by
  have he := (P.raw_eq_effective h x.2 a).symm
  have hm : P.effective (P.label x a) x ∈ P.attractor := he ▸ P.raw_mem h a x.2
  simp only [step,dite_eq_left hm]
  exact he

/-- The inside-out decoder for a prescribed starting point always produces a
prefix of a genuine infinite recorded address after reversing the order of letters. -/
theorem realise_record {b : ℝ} (h : P.Valid b) (i₀ : O) (v : List (Letter Unit C))
    (ω : ℕ → Letter O C) :
    ∃ τ : ℕ → Letter O C, P.address τ =
      prependWord (record (fun (x : P.attractor) a => P.label x (subletter i₀ a)) P.step
        ⟨project P.raw ω,⟨ω,rfl⟩⟩ v).reverse (P.address ω) := by
  induction v generalizing ω with
  | nil => exact ⟨ω,rfl⟩
  | cons a v ih =>
    let τ := RecordedDynamics.prepend (subletter i₀ a) ω
    obtain ⟨y,hy⟩ := ih τ
    refine ⟨y,?_⟩
    have he : P.step ⟨project P.raw ω,⟨ω,rfl⟩⟩ (P.label (project P.raw ω) (subletter i₀ a)) =
        ⟨project P.raw τ,⟨τ,rfl⟩⟩ := by
      apply Subtype.ext
      exact (P.step_label h _ _).trans (project_prepend h.full_contracts h.nonneg h.lt_one _ _).symm
    simp only [record,List.reverse_cons,prependWord_append,he]
    rw [hy,P.address_prepend]
    rfl

theorem record_length {A B X : Type*} (label : X → A → B) (step : X → B → X)
    (x : X) (v : List A) : (record label step x v).length = v.length := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => simp [record,ih]

theorem ofFn_prepend_prefix {A : Type*} (v : List A) (ω : ℕ → A) {n : ℕ} (hn : v.length=n) :
    List.ofFn (fun i : Fin n => prependWord v ω i) = v := by
  subst n
  rw [show (fun i : Fin v.length => prependWord v ω i) = v.get from
    funext (prependWord_prefix v ω),List.ofFn_get]

open Classical in
/-- The same recorded language written in the order in which maps are applied. -/
noncomputable def appliedWords [Fintype O] [Fintype C] (n : ℕ) : Finset (List (Letter O (J×C))) :=
  (prefixes P.language n).image (fun u => (List.ofFn u).reverse)

theorem record_mem_applied [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b)
    (i₀ : O) (n : ℕ) (x : P.attractor) (w : Fin n → Letter Unit C) :
    record (fun (y : P.attractor) a => P.label y (subletter i₀ a)) P.step x (List.ofFn w) ∈
      P.appliedWords n := by
  classical
  obtain ⟨x,⟨ω,rfl⟩⟩ := x
  obtain ⟨τ,hτ⟩ := P.realise_record h i₀ (List.ofFn w) ω
  let v := record (fun (y : P.attractor) a => P.label y (subletter i₀ a)) P.step
    ⟨project P.raw ω,⟨ω,rfl⟩⟩ (List.ofFn w)
  let u := fun j : Fin n => P.address τ j
  have hlen : v.reverse.length = n := by simp [v,record_length]
  have heq : List.ofFn u = v.reverse := by
    change List.ofFn (fun j : Fin n => P.address τ j) = _
    rw [hτ]
    exact ofFn_prepend_prefix _ _ hlen
  exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.address τ,
    ⟨τ,rfl⟩,fun _ => rfl⟩,by change (List.ofFn u).reverse = v; rw [heq,List.reverse_reverse]⟩

theorem sum_applied [Fintype O] [Fintype C] (n : ℕ) (weight : List (Letter O (J×C)) → ℝ) :
    ∑ y ∈ P.appliedWords n, weight y.reverse = part P.language weight n := by
  classical
  rw [part_eq_sum_prefixes,appliedWords,Finset.sum_image]
  · simp
  · intro u _ v _ h
    exact List.ofFn_injective (by simpa using congrArg List.reverse h)

/-- Only the unmarked input has several meanings for the symbol `reset`. -/
noncomputable def ambiguous (x : P.attractor) (a : Letter O (J×C)) : Bool := by
  classical exact decide (P.mark x = none ∧ a = .reset)

theorem label_fibre [Fintype C] [DecidableEq O] [DecidableEq C] [DecidableEq J]
    (i₀ : O) (x : P.attractor) (a : Letter O (J×C)) :
    (Finset.univ.filter fun b : Letter Unit C => P.label x (subletter i₀ b) = a).card ≤
      if P.ambiguous x a then 1+Fintype.card C else 1 := by
  classical
  let S := Finset.univ.filter fun b : Letter Unit C => P.label x (subletter i₀ b) = a
  by_cases ha : P.mark x = none ∧ a = .reset
  · have hh : P.ambiguous x a = true := by simp [ambiguous,ha]
    simp only [hh,ite_true]
    let E := Finset.univ.image (fun c : C => (Letter.tag c : Letter Unit C))
    have hs : S ⊆ insert .reset E := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      cases i with
      | old y => simp [subletter,label,ha.2] at hh
      | reset => simp
      | tag c => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have he : E.card ≤ Fintype.card C := by simpa [E] using
      (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := Letter.tag (O:=Unit)))
    change S.card ≤ 1 + Fintype.card C
    calc
      _ ≤ (insert .reset E).card := Finset.card_le_card hs
      _ ≤ E.card + 1 := Finset.card_insert_le _ _
      _ ≤ _ := by omega
  · simp only [ambiguous,ha,decide_false,Bool.false_eq_true,ite_false]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    cases hm : P.mark x <;>
      cases i <;> cases j <;> cases a <;> simp_all [label,subletter]
    exact congrArg Prod.snd (hi.trans hj.symm)

/-- Uniform contractions on the interval remain so along a word, regardless of
orientation. The lower distance estimate only needs the letters actually present. -/
theorem word_maps {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (v : List A) : MapsTo (wordMap g v) I I := by
  induction v with
  | nil => exact fun _ h => h
  | cons a v ih => exact (h.maps a).comp ih

theorem word_bounds {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (v : List A) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap g v x - wordMap g v y| ≤ b^v.length * |x-y| := by
  induction v with
  | nil => simp
  | cons a v ih =>
    exact (h.bound a _ (word_maps h v hx) _ (word_maps h v hy)).trans
      ((mul_le_mul_of_nonneg_left ih hb).trans_eq (by simp [pow_succ]; ring))

theorem word_lower {A : Type*} {g : A → ℝ → ℝ} {b r : ℝ} (h : Contracts g b) (hr : 0 ≤ r)
    (v : List A) (hmin : ∀ a ∈ v, ∀ x ∈ I, ∀ y ∈ I,
      r * |x-y| ≤ |g a x-g a y|) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    r^v.length * |x-y| ≤ |wordMap g v x - wordMap g v y| := by
  induction v with
  | nil => simp
  | cons a v ih =>
    calc
      _ = r * (r^v.length * |x-y|) := by simp [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (fun t ht => hmin t (List.mem_cons_of_mem _ ht))) hr
      _ ≤ _ := hmin a (List.mem_cons_self ..) _ (word_maps h v hx) _ (word_maps h v hy)

theorem intervalLip_word_bounds {A : Type*} {g : A → ℝ → ℝ} {b r : ℝ} (h : Contracts g b)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (v : List A)
    (hmin : ∀ a ∈ v, ∀ x ∈ I, ∀ y ∈ I, r*|x-y| ≤ |g a x-g a y|) :
    r^v.length ≤ intervalLip (wordMap g v) ∧ intervalLip (wordMap g v) ≤ b^v.length := by
  let S := {q : ℝ | ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ q = |wordMap g v x-wordMap g v y|/|x-y|}
  have hupper : b^v.length ∈ upperBounds S := by
    rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (word_bounds h hb v hx hy)
  have hx : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have hy : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hs : |wordMap g v 0-wordMap g v 1| ∈ S := by
    exact ⟨0,hx,1,hy,zero_ne_one,by norm_num⟩
  have hl := word_lower h hr v hmin hx hy
  norm_num at hl
  exact ⟨hl.trans (le_csSup ⟨_,hupper⟩ hs),csSup_le ⟨_,hs⟩ hupper⟩

/-- All effective letters arising in the auxiliary uniform subsystem have the same
lower distance bound as the distinguished original map and the affine gap maps. -/
theorem record_minimum {b : ℝ} (h : P.Valid b) (i₀ : O)
    (hr : 0 ≤ P.ratio) (hF : ∀ x ∈ I, ∀ y ∈ I, P.ratio*|x-y| ≤ |P.original i₀ x-P.original i₀ y|)
    (x : P.attractor) (v : List (Letter Unit C)) (q : ℝ) (hq : 0 ≤ q) :
    (P.ratio ^ q) ^ v.length ≤ intervalLip (wordMap P.effective
      (record (fun (y : P.attractor) a => P.label y (subletter i₀ a)) P.step x v).reverse) ^ q := by
  let f := fun (x : P.attractor) a => P.label x (subletter i₀ a)
  have hletter (x : P.attractor) (a : Letter Unit C) : ∀ y ∈ I, ∀ z ∈ I,
      P.ratio*|y-z| ≤ |P.effective (f x a) y - P.effective (f x a) z| := by
    intro y hy z hz
    cases a with
    | old _ => exact hF y hy z hz
    | reset =>
      change _ ≤ |P.ratio*y+P.offset-(P.ratio*z+P.offset)|
      rw [show P.ratio*y+P.offset-(P.ratio*z+P.offset) = P.ratio*(y-z) by ring,abs_mul,abs_of_nonneg hr]
    | tag c =>
      cases hm : P.mark x with
      | none => simp [f, effective,subletter,label,hm,branch,← mul_sub,abs_mul,abs_of_nonneg hr]
      | some j => simp [f,effective,subletter,label,hm,branch,← mul_sub,abs_mul,abs_of_nonneg hr]
  have hmin (x : P.attractor) (w : List (Letter Unit C)) :
      ∀ a ∈ record f P.step x w, ∀ y ∈ I, ∀ z ∈ I, P.ratio*|y-z| ≤ |P.effective a y-P.effective a z| := by
    induction w generalizing x with
    | nil => simp [record]
    | cons i w ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hletter x i
      · exact ih _ a ha
  let w := record f P.step x v
  have hl := (intervalLip_word_bounds h.recorded_contracts h.nonneg hr w.reverse
    (fun a ha => hmin x v a (List.mem_reverse.mp ha))).1
  have hlen : w.reverse.length = v.length := by simp [w,record_length]
  rw [hlen] at hl
  exact (by rw [← Real.rpow_mul_natCast hr, mul_comm,Real.rpow_natCast_mul hr] : (P.ratio^q)^v.length = (P.ratio^v.length)^q).trans_le
    (Real.rpow_le_rpow (pow_nonneg hr _) hl hq)

theorem lip_nonneg (f : ℝ → ℝ) : 0 ≤ intervalLip f := by
  apply Real.sSup_nonneg
  rintro a ⟨x,_,y,_,_,rfl⟩
  exact div_nonneg (abs_nonneg _) (abs_nonneg _)

theorem subbranch_lipschitz [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b)
    (i₀ : O) (a : Letter Unit C) :
    LipschitzWith ⟨b,h.nonneg⟩ (P.subbranch h i₀ a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact h.full_contracts.bound (subletter i₀ a) x ((P.isAttractor h).subset_I x.2)
    y ((P.isAttractor h).subset_I y.2)

open MeasureTheory

theorem measurable_unmarked {b : ℝ} (h : P.Valid b) :
    MeasurableSet {x : P.attractor | P.mark x = none} := by
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [(continuous_subtype_val.continuousAt.eventually (h.flat (x:ℝ) x.2))] with y hy
  exact hy.1.trans hx

/-- The lower word-count bound is for the actual recorded interval partition, at
a genuine stationary distribution of the selected subsystem. -/
theorem actual_uniform_bound [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b) (i₀ : O)
    (hr : 0 ≤ P.ratio) (hF : ∀ x ∈ I, ∀ y ∈ I, P.ratio*|x-y| ≤ |P.original i₀ x-P.original i₀ y|)
    (μ : Measure P.attractor) [IsProbabilityMeasure μ]
    (hs : μ = ∑ i, (Fintype.card (Letter Unit C) : ℝ≥0∞)⁻¹ • μ.map (P.subbranch h i₀ i))
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (Fintype.card (Letter Unit C) : ℝ)^n * (P.ratio^q)^n ≤
      2 * ((1 + Fintype.card C : ℕ):ℝ)^(2*((n:ℝ)*μ.real {x : P.attractor | P.mark x = none})) *
        P.partition q n := by
  classical
  let : Nonempty (Letter Unit C) := ⟨.reset⟩
  let : Nonempty P.attractor := (P.isAttractor h).nonempty.to_subtype
  let f := fun (x : P.attractor) a => P.label x (subletter i₀ a)
  let w := fun v => intervalLip (wordMap P.effective v)^q
  have H := RecordedDynamics.uniform_recording_bound (P.subbranch h i₀)
    (fun i => (P.subbranch_lipschitz h i₀ i).continuous.measurable) μ hs
    {x : P.attractor | P.mark x = none} (P.measurable_unmarked h) f P.step P.ambiguous
    (1+Fintype.card C) n (by omega)
    (fun x i => Subtype.ext (P.step_label h x _))
    (fun x a ha => (of_decide_eq_true ha).1) (P.label_fibre i₀) (P.appliedWords n)
    (fun v => w v.reverse) ((P.ratio^q)^n) (pow_nonneg (Real.rpow_nonneg hr _) _)
    (P.record_mem_applied h i₀ n) (fun v _ => Real.rpow_nonneg (lip_nonneg _) _)
    (fun x v => by simpa [w,f] using P.record_minimum h i₀ hr hF x (List.ofFn v) q hq)
  change _ ≤ _ * P.partition q n
  unfold partition
  rw [← P.sum_applied n w]
  exact H

theorem stationary_subbranches [Fintype O] [Fintype C] {b : ℝ} (h : P.Valid b) (i₀ : O)
    (hinj : ∀ i, Function.Injective (P.subbranch h i₀ i))
    (hfix : ¬∃ x, ∀ i, P.subbranch h i₀ i x = x) :
    ∃ μ : Measure P.attractor, IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧
      μ = ∑ i, (Fintype.card (Letter Unit C) : ℝ≥0∞)⁻¹ • μ.map (P.subbranch h i₀ i) := by
  let : Nonempty (Letter Unit C) := ⟨.reset⟩
  let : Nonempty P.attractor := (P.isAttractor h).nonempty.to_subtype
  let : CompactSpace P.attractor := isCompact_iff_compactSpace.mp (P.compact_attractor h)
  exact RecordedDynamics.exists_stationary_no_atoms (P.subbranch h i₀) ⟨b,h.nonneg⟩ h.lt_one
    (P.subbranch_lipschitz h i₀) hinj hfix

end Model

end SmoothDimensionDrop.RecordedStage
