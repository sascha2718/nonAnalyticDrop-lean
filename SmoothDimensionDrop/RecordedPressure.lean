module

public import SmoothDimensionDrop.Gaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Separation.Profinite

@[expose] public section

/-!
# Finite recording and pressure increments

Words in the finite decoder are read from their innermost letter. The state and each
recorded letter determine the following state, even when several full letters give the
same recording. This permits a direct count of the fibres with a prescribed initial point.
-/

namespace SmoothDimensionDrop.RecordedPressure

open Filter Topology

section Decoder

variable {A B X : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Record the letters in application order, starting from the specified state. -/
def record (label : X → A → B) (step : X → B → X) : X → List A → List B
  | _, [] => []
  | x, a :: w => label x a :: record label step (step x (label x a)) w

/-- All possible full words for a given record and starting state. -/
def lifts (label : X → A → B) (step : X → B → X) : X → List B → Finset (List A)
  | _, [] => {[]}
  | x, b :: v =>
    (((Finset.univ.filter fun a => label x a = b) ×ˢ lifts label step (step x b) v).image
      fun p => p.1 :: p.2)

theorem mem_lifts_record (label : X → A → B) (step : X → B → X) (x : X) (w : List A) :
    w ∈ lifts label step x (record label step x w) := by
  induction w generalizing x with
  | nil => simp [lifts, record]
  | cons a w ih => simpa [lifts, record] using ih _

/-- The number of ambiguous positions, calculated from the record alone. -/
def visits (amb : X → B → Bool) (step : X → B → X) : X → List B → ℕ
  | _, [] => 0
  | x, b :: v => (if amb x b then 1 else 0) + visits amb step (step x b) v

theorem card_lifts_le (label : X → A → B) (step : X → B → X)
    (amb : X → B → Bool) (M : ℕ)
    (h : ∀ x b, (Finset.univ.filter fun a => label x a = b).card ≤
      if amb x b then M else 1) (x : X) (v : List B) :
    (lifts label step x v).card ≤ M ^ visits amb step x v := by
  induction v generalizing x with
  | nil => simp [lifts, visits]
  | cons b v ih =>
    calc
      _ ≤ _ := Finset.card_image_le
      _ = _ := Finset.card_product _ _
      _ ≤ (if amb x b then M else 1) * M ^ visits amb step (step x b) v :=
        Nat.mul_le_mul (h x b) (ih _)
      _ = _ := by cases e : amb x b <;> simp [visits, e, pow_add]

end Decoder

/-- Regroup a partition sum by its old words. The weights agree on each fibre. -/
theorem sum_recorded_le_of_fibres {A B : Type*} [DecidableEq B]
    (s : Finset A) (t : Finset B) (f : A → B) (w : B → ℝ) (C : ℝ)
    (hf : ∀ a ∈ s, f a ∈ t) (hw : ∀ b ∈ t, 0 ≤ w b)
    (hc : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ C) :
    ∑ a ∈ s, w (f a) ≤ C * ∑ b ∈ t, w b := by
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.sum_congr rfl fun a ha => congrArg w (Finset.mem_filter.mp ha).2, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc b hb) (hw b hb)

/-- Compare two limiting logarithmic partition sums with a bounded end correction. -/
theorem pressure_le_of_log_bound {Z Y : ℕ → ℝ} {p q c d : ℝ}
    (hp : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 p))
    (hq : Tendsto (fun n : ℕ => Real.log (Y n) / n) atTop (𝓝 q))
    (h : ∀ n : ℕ, Real.log (Y n) ≤ Real.log (Z n) + n * c + d) :
    q ≤ p + c := by
  have hl := (hp.add_const c).add (tendsto_const_div_atTop_nhds_zero_nat d)
  apply le_of_tendsto_of_tendsto hq (by simpa using hl)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change Real.log (Y n) / n ≤ (Real.log (Z n) / n + c) + d / n
  rw [div_le_iff₀ hn']
  exact (h n).trans_eq (by field_simp)

section Language

variable {A : Type*} [Fintype A]

/-- The occurrence of a word as an initial recorded block. -/
def Occurs (X : Set (ℕ → A)) {n : ℕ} (w : Fin n → A) : Prop :=
  ∃ ω ∈ X, ∀ i : Fin n, ω i = w i

/-- A partition sum over words in the language of the recorded shift. -/
noncomputable def part (X : Set (ℕ → A)) (weight : List A → ℝ) (n : ℕ) : ℝ := by
  classical exact ∑ w : Fin n → A, if Occurs X w then weight (List.ofFn w) else 0

open Classical in
/-- The finite prefix language at one level. -/
noncomputable def prefixes (X : Set (ℕ → A)) (n : ℕ) : Finset (Fin n → A) :=
  Finset.univ.filter fun u => Occurs X u

theorem part_eq_sum_prefixes (X : Set (ℕ → A)) (w : List A → ℝ) (n : ℕ) :
    part X w n = ∑ u ∈ prefixes X n, w (List.ofFn u) := by
  simp [part,prefixes,Finset.sum_filter]

/-- The logarithmic partition sums of a shift-invariant language with submultiplicative
weights are subadditive. -/
theorem log_part_subadditive (X : Set (ℕ → A))
    (hX : ∀ ω ∈ X, ∀ m, (fun j => ω (m+j)) ∈ X)
    (weight : List A → ℝ) (hnn : ∀ w, 0 ≤ weight w)
    (hmul : ∀ u v, weight (u ++ v) ≤ weight u * weight v) (hpos : ∀ n, 0 < part X weight n) :
    Subadditive fun n => Real.log (part X weight n) := by
  classical
  intro m n
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  refine Real.log_le_log (hpos _) ?_
  unfold part
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  apply Finset.sum_le_sum
  rintro ⟨u,v⟩ _
  change (if Occurs X (Fin.append u v) then weight (List.ofFn (Fin.append u v)) else 0) ≤ _
  by_cases h : Occurs X (Fin.append u v)
  · obtain ⟨ω,hω,hw⟩ := id h
    have hu : Occurs X u := ⟨ω,hω,fun i => by simpa using hw (Fin.castAdd n i)⟩
    have hv : Occurs X v := ⟨_,hX ω hω m,fun i => by simpa using hw (Fin.natAdd m i)⟩
    simpa [h, hu, hv, List.ofFn_fin_append] using hmul (List.ofFn u) (List.ofFn v)
  · simp only [h, ite_false]
    exact mul_nonneg (by split <;> simp_all) (by split <;> simp_all)

theorem geometric_le_part (X : Set (ℕ → A)) (hX : X.Nonempty)
    (weight : List A → ℝ) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ w, a ^ w.length ≤ weight w) (n : ℕ) :
    a ^ n ≤ part X weight n := by
  classical
  obtain ⟨ω,hω⟩ := hX
  rw [part_eq_sum_prefixes]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (pow_pos ha _).le.trans (hlo _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ω,hω,fun _ => rfl⟩))
  simpa using hlo (List.ofFn fun i : Fin n => ω i)

/-- Existence of the geometric pressure for a finite-alphabet recorded shift. -/
theorem exists_pressure (X : Set (ℕ → A)) (hX : X.Nonempty)
    (hshift : ∀ ω ∈ X, ∀ m, (fun j => ω (m+j)) ∈ X)
    (weight : List A → ℝ) (hmul : ∀ u v, weight (u ++ v) ≤ weight u * weight v)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ w, a ^ w.length ≤ weight w) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => Real.log (part X weight n) / n) atTop (𝓝 p) := by
  have low := geometric_le_part X hX weight a ha hlo
  have hsub := log_part_subadditive X hshift weight (fun w => (pow_pos ha _).le.trans (hlo w))
    hmul fun n => (pow_pos ha n).trans_le (low n)
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨min 0 (Real.log a), ?_⟩⟩
  rintro _ ⟨n,rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · apply (min_le_right _ _).trans
    rw [le_div_iff₀ (Nat.cast_pos.2 hn)]
    simpa [Real.log_pow, mul_comm] using Real.log_le_log (pow_pos ha n) (low n)

end Language

/-- Positive partition functions with negative logarithmic growth tend to zero. -/
theorem tendsto_zero_of_negative_pressure {Z : ℕ → ℝ} {p : ℝ}
    (hZ : ∀ n, 0 < Z n) (hp : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 p))
    (hneg : p < 0) : Tendsto Z atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (p/2)) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun n => (hZ n).le) _ (Real.tendsto_exp_atBot.comp hlim)
  filter_upwards [hp.eventually_lt_const (by linarith : p < p/2),eventually_gt_atTop 0]
    with n hn hnat
  have hlog := (div_lt_iff₀ (Nat.cast_pos.2 hnat : (0 : ℝ) < n)).mp hn
  simpa [mul_comm, Real.exp_log (hZ n)] using (Real.exp_le_exp.mpr hlog.le)

/-- The counting form of Markov's inequality used for the uniform choice of words. -/
theorem half_card_of_mean_le {A : Type*} (s : Finset A) (V : A → ℝ) (m : ℝ)
    (hV : ∀ w ∈ s, 0 ≤ V w) (hmean : ∑ w ∈ s, V w ≤ s.card * m) :
    (s.card : ℝ) ≤ 2 * ((s.filter fun w => V w ≤ 2*m).card : ℝ) := by
  have hc : ((s.filter fun w => V w ≤ 2*m).card : ℝ) + (s.filter fun w => ¬ V w ≤ 2*m).card =
      s.card := by exact_mod_cast s.card_filter_add_card_filter_not _
  rcases (s.filter fun w => ¬ V w ≤ 2*m).eq_empty_or_nonempty with hb | hb
  · rw [hb] at hc
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hc
    linarith [Nat.cast_nonneg (α := ℝ) (s.filter fun w => V w ≤ 2*m).card]
  · have hl := Finset.sum_lt_sum_of_nonempty hb (f := fun _ => 2*m)
      fun w hw => lt_of_not_ge (Finset.mem_filter.mp hw).2
    have hu := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun w => ¬ V w ≤ 2*m) s) fun w hw _ => hV w hw
    simp only [Finset.sum_const, nsmul_eq_mul] at hl
    nlinarith [Finset.sum_nonneg hV]

/-- The selection of the finite marking from the partition estimates, before
moving the translations. The number of extra terminal letters may depend on the
newly marked piece. The marking stops immediately before the first index of
nonnegative pressure. -/
theorem exists_finite_marking {Z S : ℕ → ℕ → ℝ} {p q μ : ℕ → ℝ} {M N r t gap : ℝ}
    {L : ℕ} (k : ℕ → ℕ) (hM : 1 ≤ M) (hN : 0 < N) (hr : 0 < r) (hZ : ∀ j n, 0 < Z j n)
    (hp : ∀ j, Tendsto (fun n : ℕ => Real.log (Z j n) / n) atTop (𝓝 (p j)))
    (hq : ∀ j, Tendsto (fun n : ℕ => Real.log (S j n) / n) atTop (𝓝 (q j)))
    (hsub : ∀ j n, Z (j+1) n ≤ M ^ (1+n/L+k j) * Z j n)
    (hcount : ∀ j (n : ℕ), N ^ n * (r ^ t) ^ n ≤
      2 * M ^ (2*(n:ℝ)*μ j) * Z j n)
    (hcompare : ∀ j (n : ℕ), Z j n ≤ S j n * Real.exp (-(n:ℝ)*gap))
    (hμ : Tendsto μ atTop (𝓝 0)) (hfull : 0 < Real.log (N * r ^ t))
    (hstart : p 0 + Real.log M / L < 0) (hgap : Real.log M / L < gap) :
    ∃ j, 1 ≤ j ∧ p j < 0 ∧ 0 < q j := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hinc (j : ℕ) : p (j+1) ≤ p j + Real.log M / L := by
    apply pressure_le_of_log_bound (d := (1+k j) * Real.log M) (hp j) (hp (j+1))
    intro n
    have hl := Real.log_le_log (hZ (j+1) n) (hsub j n)
    rw [Real.log_mul (pow_pos hpos _).ne' (hZ j n).ne', Real.log_pow] at hl
    push_cast at hl
    have hlog := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := n) (n := L))
      (Real.log_nonneg hM)
    linarith [show (n : ℝ) / L * Real.log M = n * (Real.log M / L) by ring]
  have hlower (j : ℕ) : p j + gap ≤ q j := by
    have := pressure_le_of_log_bound (c := -gap) (d := 0) (hq j) (hp j) fun n => by
      have h := Real.log_le_log (hZ j n) (hcompare j n)
      rw [Real.log_mul (pos_of_mul_pos_left ((hZ j n).trans_le (hcompare j n))
        (Real.exp_pos _).le).ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    linarith
  have hend : ∃ j, 0 ≤ p j := by
    have hlim : Tendsto (fun j => 2 * μ j * Real.log M) atTop (𝓝 0) := by
      simpa using (hμ.const_mul 2).mul_const (Real.log M)
    obtain ⟨j,hj⟩ := (hlim.eventually_lt_const hfull).exists
    refine ⟨j,(sub_pos.mpr hj).le.trans ?_⟩
    have hlog (n : ℕ) : (n:ℝ) * (Real.log (N*r^t)-2*μ j*Real.log M) ≤
        Real.log (Z j n) + Real.log 2 := by
      have h := Real.log_le_log (by positivity) (hcount j n)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (hZ j n).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hpos] at h
      rw [Real.log_mul hN.ne' (by positivity)]
      linarith
    have hl := (hp j).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hl)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ ≤ Real.log (Z j n)/n + Real.log 2/n
    rw [← add_div, le_div_iff₀ (Nat.cast_pos.2 hn)]
    simpa [mul_comm] using hlog n
  have hstep0 : 0 ≤ Real.log M / L := div_nonneg (Real.log_nonneg hM) (Nat.cast_nonneg _)
  obtain ⟨c, hc, hmin⟩ : ∃ c, 0 ≤ p c ∧ ∀ m < c, p m < 0 :=
    ⟨_, Nat.find_spec hend, fun m hm => lt_of_not_ge (Nat.find_min hend hm)⟩
  obtain _ | _ | j := c
  · linarith
  · linarith [hinc 0]
  · exact ⟨j+1, by omega, hmin _ (by omega), by linarith [hinc (j+1), hlower (j+1)]⟩

/-- Disjoint compact sets of symbolic addresses are distinguished by one common
finite lookahead. Apply this to the preimages of a clopen piece and its complement. -/
theorem exists_finite_lookahead {A : Type*} [TopologicalSpace A] [T2Space A]
    (P Q : Set (ℕ → A)) (hP : IsCompact P) (hQ : IsCompact Q) (hd : Disjoint P Q) :
    ∃ k : ℕ, ∀ x ∈ P, ∀ y ∈ Q, ∃ i < k, x i ≠ y i := by
  let V (n : ℕ) : Set ((ℕ → A) × (ℕ → A)) := ⋃ i < n, {z | z.1 i ≠ z.2 i}
  have hcover : P ×ˢ Q ⊆ ⋃ n, V n := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp
      (show x ≠ y from fun h => Set.disjoint_left.mp hd hx (h ▸ hy))
    exact Set.mem_iUnion.mpr ⟨i+1,Set.mem_biUnion i.lt_succ_self hi⟩
  obtain ⟨k,hk⟩ := (hP.prod hQ).elim_directed_cover V (fun n => isOpen_biUnion fun i _ =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)) hcover
    (Monotone.directed_le fun m n h => Set.biUnion_mono (fun i hi => lt_of_lt_of_le hi h)
      fun _ _ => subset_rfl)
  exact ⟨k,fun x hx y hy => by simpa [V] using hk (show (x,y) ∈ P ×ˢ Q from ⟨hx,hy⟩)⟩

/-- A countable disjoint family of clopen pieces covering the inactive points outside the
short-word fixed points. Each piece has the simultaneous return bound, and the first piece
contains a prescribed point outside the short-word fixed points if this point is inactive. -/
theorem exists_return_cover {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    (s : Finset ι) (g : ι → X → X) (O : Set X) (hO : IsOpen O) (x : X)
    (hfix : ∀ i ∈ s, g i x ≠ x) (hc : ∀ i ∈ s, Continuous (g i)) :
    ∃ W : ℕ → Set X, (x ∈ O → x ∈ W 0) ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ n, IsClopen (W n) ∧ W n ⊆ O ∧ ∀ i ∈ s, Disjoint (g i '' W n) (W n)) ∧
      {y ∈ O | ∀ i ∈ s, g i y ≠ y} ⊆ ⋃ n, W n := by
  classical
  let K := {y ∈ O | ∀ i ∈ s, g i y ≠ y}
  rcases K.eq_empty_or_nonempty with he | ⟨y₀,hy₀⟩
  · exact ⟨fun _ => ∅,fun hx => (Set.eq_empty_iff_forall_notMem.1 he x ⟨hx,hfix⟩).elim,
      by simp [Pairwise],by simp [isClopen_empty],by simp [K,he]⟩
  have hloc (y : K) :
      ∃ W : Set X, IsClopen W ∧ ↑y ∈ W ∧ W ⊆ O ∧ ∀ i ∈ s, Disjoint (g i '' W) W := by
    have hN (i) (hi : i ∈ s) : ∃ N ∈ 𝓝 (y : X), Disjoint (g i '' N) N := by
      obtain ⟨U,V,hU,hV,hgx,hxV,hUV⟩ := t2_separation (y.2.2 i hi)
      refine ⟨V ∩ g i ⁻¹' U,Filter.inter_mem (hV.mem_nhds hxV)
        ((hc i hi).continuousAt.preimage_mem_nhds (hU.mem_nhds hgx)),
        hUV.mono ?_ Set.inter_subset_left⟩
      rintro _ ⟨z,hz,rfl⟩
      exact hz.2
    choose! N hN hd using hN
    obtain ⟨W,hW,hxW,hsub⟩ := compact_exists_isClopen_in_isOpen isOpen_interior
      (mem_interior_iff_mem_nhds.2 (Filter.inter_mem (hO.mem_nhds y.2.1)
        ((biInter_finset_mem s).2 hN)))
    have hsub' := hsub.trans interior_subset
    have hWN (i) (hi : i ∈ s) : W ⊆ N i := fun z hz => Set.mem_iInter₂.mp (hsub' hz).2 i hi
    exact ⟨W,hW,hxW,fun z hz => (hsub' hz).1,fun i hi =>
      (hd i hi).mono (Set.image_mono (hWN i hi)) (hWN i hi)⟩
  choose U hU hyU hUO hUr using hloc
  have : Nonempty K := ⟨⟨y₀,hy₀⟩⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof K).indexed_countable_subcover U
    (fun i => (hU i).isOpen) (fun y h => Set.mem_iUnion.mpr ⟨⟨y,h⟩,hyU ⟨y,h⟩⟩)
  let y₁ : K := if hx : x ∈ O then ⟨x,hx,hfix⟩ else ⟨y₀,hy₀⟩
  let W (n : ℕ) := U (Nat.casesOn n y₁ f : K)
  refine ⟨disjointed W,fun hx => ?_,disjoint_disjointed W,fun n => ?_,?_⟩
  · rw [disjointed_zero]
    convert hyU y₁
    simp [y₁,hx]
  · have hle := disjointed_le W n
    refine ⟨?_,hle.trans (hUO _),fun i hi => (hUr _ i hi).mono (Set.image_mono hle) hle⟩
    rw [disjointed_apply,Finset.sup_set_eq_biUnion]
    exact (hU _).diff (isClopen_biUnion_finset fun _ _ => hU _)
  · rw [iUnion_disjointed]
    exact hf.trans (Set.iUnion_subset fun n => Set.subset_iUnion W (n+1))

/-- Marking one more physical piece multiplies the recorded partition sums by at most
`M ^ (1+n/L+k)`. An old word has at most `M` lifts at each gate position and at each of its
last `k` positions, whose gate memberships may depend on letters beyond its end, and a single
lift elsewhere. -/
theorem part_le_of_gates {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (X : Set (ℕ → A)) (Y : Set (ℕ → B)) (erase : B → A)
    (old : A → B) (gate : (ℕ → A) → ℕ → Prop) (L k M : ℕ) (hL : 0 < L) (hM : 1 ≤ M)
    (hπ : ∀ y ∈ Y, erase ∘ y ∈ X)
    (hfibre : ∀ a, (Finset.univ.filter fun b => erase b = a).card ≤ M)
    (hforced : ∀ y ∈ Y, ∀ i, ¬gate (erase ∘ y) i → y i = old (erase (y i)))
    (hlook : ∀ x ∈ X, ∀ z ∈ X, ∀ i, (∀ j : Fin k, x (i+1+j) = z (i+1+j)) → gate z i → gate x i)
    (hgap : ∀ x ∈ X, ∀ i j, gate x i → gate x j → i < j → i+L ≤ j)
    (w : List A → ℝ) (hw : ∀ v, 0 ≤ w v) (n : ℕ) :
    part Y (fun v => w (v.map erase)) n ≤ ((M ^ (1+n/L+k) : ℕ) : ℝ) * part X w n := by
  classical
  let f := fun (v : Fin n → B) i => erase (v i)
  have hf : ∀ v ∈ prefixes Y n, f v ∈ prefixes X n := by
    intro v hv
    obtain ⟨y,hy,heq⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,erase ∘ y,hπ y hy,fun i => congrArg erase (heq i)⟩
  have hcard (u : Fin n → A) (hu : u ∈ prefixes X n) :
      (((prefixes Y n).filter fun v => f v = u).card : ℝ) ≤ ((M ^ (1+n/L+k) : ℕ) : ℝ) := by
    obtain ⟨x,hx,hux⟩ := (Finset.mem_filter.mp hu).2
    let T := Finset.univ.filter fun i : Fin n => gate x i
    let R := Finset.univ.filter fun i : Fin n => n ≤ i.val+k
    let E := T ∪ R
    have hT : T.card ≤ n/L+1 := Gaps.card_le_of_gap hL T (fun i hi j hj h =>
      hgap x hx i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h)
    have hR : R.card ≤ k := (Finset.card_le_card_of_injOn (fun i : Fin n => n-1-i.val)
      (fun i hi => by simp [R] at hi; simp; omega)
      (fun i _ j _ h => Fin.ext (by simp at h; omega))).trans_eq (Finset.card_range k)
    have hE : E.card ≤ 1+n/L+k := (Finset.card_union_le T R).trans (by omega)
    let choices (i : Fin n) : Finset B := if i ∈ E then Finset.univ.filter
      (fun b => erase b = u i) else {old (u i)}
    have hle : ((prefixes Y n).filter fun v => f v = u).card ≤ M ^ (1+n/L+k) := by
      calc
        _ ≤ (Fintype.piFinset choices).card := Finset.card_le_card fun v hv => ?_
        _ = ∏ i, (choices i).card := Fintype.card_piFinset _
        _ ≤ ∏ i : Fin n, (if i ∈ E then M else 1) :=
          Finset.prod_le_prod fun i _ => by by_cases he : i ∈ E <;> simp [choices,he,hfibre]
        _ = M ^ E.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right hM hE
      refine Fintype.mem_piFinset.mpr fun i => ?_
      obtain ⟨hvY,hvu⟩ := Finset.mem_filter.mp hv
      obtain ⟨y,hy,hyv⟩ := (Finset.mem_filter.mp hvY).2
      have hvu (i : Fin n) : erase (v i) = u i := congrFun hvu i
      by_cases he : i ∈ E
      · simpa [choices,he] using hvu i
      obtain ⟨hnmark,hstay⟩ : ¬gate x i ∧ i.val + k < n := by simpa [E,T,R] using he
      have hagree (j : Fin k) : x (i+1+j) = (erase ∘ y) (i+1+j) := by
        let l : Fin n := ⟨i.val+1+j.val,by omega⟩
        exact (hux l).trans ((hvu l).symm.trans (congrArg erase (hyv l).symm))
      have heq := hforced y hy i fun hg => hnmark (hlook x hx _ (hπ y hy) i hagree hg)
      rw [hyv i,hvu i] at heq
      simpa [choices,he] using heq
    exact_mod_cast hle
  rw [part_eq_sum_prefixes,part_eq_sum_prefixes]
  simpa [f,List.map_ofFn,Function.comp_def] using sum_recorded_le_of_fibres
    (prefixes Y n) (prefixes X n) f (fun u => w (List.ofFn u)) _ hf (fun u _ => hw _) hcard

end SmoothDimensionDrop.RecordedPressure
