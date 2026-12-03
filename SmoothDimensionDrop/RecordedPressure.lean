module

public import SmoothDimensionDrop.Gaps
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite recording and pressure increments

Words in the finite decoder are read from their innermost letter. The state and each
recorded letter determine the following state, even when several full letters give the
same recording. This permits a direct count of the fibres with a prescribed initial point.
-/

namespace SmoothDimensionDrop.RecordedPressure

open Filter Topology TopologicalSpace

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

theorem mem_lifts_iff (label : X → A → B) (step : X → B → X)
    (x : X) (v : List B) (w : List A) :
    w ∈ lifts label step x v ↔ record label step x w = v := by
  induction v generalizing x w with
  | nil => cases w <;> simp [lifts, record]
  | cons b v ih =>
    cases w with
    | nil => simp [lifts, record]
    | cons a w =>
      simp only [lifts, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists, List.cons.injEq, record]
      constructor
      · rintro ⟨a', w', ⟨h, hw⟩, rfl, rfl⟩
        exact ⟨h, h ▸ (ih _ _).1 hw⟩
      · rintro ⟨h, hw⟩
        exact ⟨a, w, ⟨h, (ih _ _).2 (h ▸ hw)⟩, rfl, rfl⟩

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
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  calc
    ∑ a ∈ s with f a = b, w (f a) = ∑ a ∈ s with f a = b, w b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc b hb) (hw b hb)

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
  apply (div_le_iff₀ hn').2
  calc
    _ ≤ _ := h n
    _ = _ := by field_simp

/-- Stop immediately before the first crossing. A sufficiently small increment keeps
the first support and leaves positive pressure at the smaller exponent. -/
theorem exists_before_crossing (p q : ℕ → ℝ) {step gap : ℝ}
    (hstart : p 0 + step < 0) (hstep : ∀ j, p (j+1) ≤ p j + step)
    (hgap : step < gap) (hlower : ∀ j, p j + gap ≤ q j)
    (hend : ∃ j, 0 ≤ p j) (hstep0 : 0 ≤ step) :
    ∃ j, 1 ≤ j ∧ -step ≤ p j ∧ p j < 0 ∧ 0 < q j := by
  classical
  let k := Nat.find hend
  have hk : 0 ≤ p k := Nat.find_spec hend
  have h0 : p 0 < 0 := by linarith
  have h1 : p 1 < 0 := by have := hstep 0; simp at this; linarith
  have htwo : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> linarith
  let j := k - 1
  have heq : j + 1 = k := by dsimp [j]; omega
  have hj : ¬ 0 ≤ p j := Nat.find_min hend (show j < k by omega)
  rw [← heq] at hk
  refine ⟨j, by omega, ?_, lt_of_not_ge hj, ?_⟩ <;>
    linarith [hstep j, hlower j]

section Language

variable {A : Type*} [Fintype A]

/-- The occurrence of a word as an initial recorded block. -/
def Occurs (X : Set (ℕ → A)) {n : ℕ} (w : Fin n → A) : Prop :=
  ∃ ω ∈ X, ∀ i : Fin n, ω i = w i

omit [Fintype A] in
theorem occurs_factors {X : Set (ℕ → A)}
    (hX : ∀ ω ∈ X, ∀ m, (fun j => ω (m+j)) ∈ X)
    {m n : ℕ} (u : Fin m → A) (v : Fin n → A) (h : Occurs X (Fin.append u v)) :
    Occurs X u ∧ Occurs X v := by
  obtain ⟨ω,hω,hw⟩ := h
  constructor
  · refine ⟨ω,hω,fun i => ?_⟩
    simpa using hw (Fin.castAdd n i)
  · refine ⟨fun j => ω (m+j),hX ω hω m,fun i => ?_⟩
    simpa using hw (Fin.natAdd m i)

/-- A partition sum over words in the language of the recorded shift. -/
noncomputable def part (X : Set (ℕ → A)) (weight : List A → ℝ) (n : ℕ) : ℝ := by
  classical exact ∑ w : Fin n → A, if Occurs X w then weight (List.ofFn w) else 0

theorem part_add_le (X : Set (ℕ → A))
    (hX : ∀ ω ∈ X, ∀ m, (fun j => ω (m+j)) ∈ X)
    (weight : List A → ℝ) (hnn : ∀ w, 0 ≤ weight w)
    (hmul : ∀ u v, weight (u ++ v) ≤ weight u * weight v) (m n : ℕ) :
    part X weight (m+n) ≤ part X weight m * part X weight n := by
  classical
  unfold part
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
  apply Finset.sum_le_sum
  rintro ⟨u,v⟩ _
  change (if Occurs X (Fin.append u v) then weight (List.ofFn (Fin.append u v)) else 0) ≤ _
  by_cases h : Occurs X (Fin.append u v)
  · obtain ⟨hu,hv⟩ := occurs_factors hX u v h
    simpa [h, hu, hv, List.ofFn_fin_append] using hmul (List.ofFn u) (List.ofFn v)
  · simp only [h, ite_false]
    exact mul_nonneg (by split <;> simp_all) (by split <;> simp_all)

theorem geometric_le_part (X : Set (ℕ → A)) (hX : X.Nonempty)
    (weight : List A → ℝ) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ w, a ^ w.length ≤ weight w) (n : ℕ) :
    a ^ n ≤ part X weight n := by
  classical
  obtain ⟨ω,hω⟩ := hX
  let w : Fin n → A := fun i => ω i
  have hw : Occurs X w := ⟨ω,hω,fun _ => rfl⟩
  unfold part
  calc
    a ^ n ≤ weight (List.ofFn w) := by simpa using hlo (List.ofFn w)
    _ = (if Occurs X w then weight (List.ofFn w) else 0) := by simp [hw]
    _ ≤ _ := Finset.single_le_sum (f := fun v : Fin n → A =>
      if Occurs X v then weight (List.ofFn v) else 0)
      (fun i _ => by split <;> first | exact (pow_pos ha _).le.trans (hlo _) | rfl) (Finset.mem_univ w)

/-- Existence of the geometric pressure for a finite-alphabet recorded shift. -/
theorem exists_pressure (X : Set (ℕ → A)) (hX : X.Nonempty)
    (hshift : ∀ ω ∈ X, ∀ m, (fun j => ω (m+j)) ∈ X)
    (weight : List A → ℝ) (hmul : ∀ u v, weight (u ++ v) ≤ weight u * weight v)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ w, a ^ w.length ≤ weight w) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => Real.log (part X weight n) / n) atTop (𝓝 p) := by
  have low := geometric_le_part X hX weight a ha hlo
  have hpos (n : ℕ) := (pow_pos ha n).trans_le (low n)
  have hsub : Subadditive fun n => Real.log (part X weight n) := by
    intro m n
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne']
    exact Real.log_le_log (hpos _) (part_add_le X hshift weight
      (fun w => (pow_pos ha _).le.trans (hlo w)) hmul m n)
  refine ⟨hsub.lim, hsub.tendsto_lim ?_⟩
  refine ⟨min 0 (Real.log a), ?_⟩
  rintro _ ⟨n,rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · apply (min_le_right _ _).trans
    rw [le_div_iff₀ (Nat.cast_pos.2 hn)]
    have hl := Real.log_le_log (pow_pos ha n) (low n)
    simpa [Real.log_pow, mul_comm] using hl

end Language

/-- Any inactive point avoiding the short-word fixed points has a clopen
neighbourhood disjoint from all of its short-word images. -/
theorem exists_clopen_no_return {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TotallyDisconnectedSpace X] (s : Finset ι) (g : ι → X → X)
    (x : X) (O : Set X) (hO : IsOpen O) (hxO : x ∈ O)
    (hcont : ∀ i ∈ s, Continuous (g i)) (hfix : ∀ i ∈ s, g i x ≠ x) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W ⊆ O ∧ ∀ i ∈ s, Disjoint (g i '' W) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨W,hW,hx,hWO⟩ := compact_exists_isClopen_in_isOpen hO hxO
    exact ⟨W,hW,hx,hWO,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W,hW,hx,hWO,hret⟩ := ih (fun k hk => hcont k (Finset.mem_insert_of_mem hk))
      (fun k hk => hfix k (Finset.mem_insert_of_mem hk))
    obtain ⟨U,V,hU,hV,hgx,hxV,hUV⟩ := t2_separation (hfix i (Finset.mem_insert_self _ _))
    have hgi := hcont i (Finset.mem_insert_self _ _)
    obtain ⟨Z,hZ,hxz,hsub⟩ := compact_exists_isClopen_in_isOpen
      ((hW.isOpen.inter hV).inter (hU.preimage hgi))
      (show x ∈ (W ∩ V) ∩ (g i ⁻¹' U) from ⟨⟨hx,hxV⟩,hgx⟩)
    have hZW : Z ⊆ W := fun _ hz => (hsub hz).1.1
    refine ⟨Z,hZ,hxz,hZW.trans hWO,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hUV.mono (fun y ⟨z,hz,heq⟩ => heq ▸ (hsub hz).2) (fun _ hz => (hsub hz).1.2)
    · exact (hret k hk).mono (Set.image_mono hZW) hZW

/-- Positive partition functions with negative logarithmic growth tend to zero. -/
theorem tendsto_zero_of_negative_pressure {Z : ℕ → ℝ} {p : ℝ}
    (hZ : ∀ n, 0 < Z n) (hp : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 p))
    (hneg : p < 0) : Tendsto Z atTop (𝓝 0) := by
  have hhalf : p < p/2 := by linarith
  have hdiv := hp.eventually_lt_const hhalf
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (p/2)) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun n => (hZ n).le) _ (Real.tendsto_exp_atBot.comp hlim)
  filter_upwards [hdiv,eventually_gt_atTop 0] with n hn hnat
  have hlog := (div_lt_iff₀ (Nat.cast_pos.2 hnat : (0 : ℝ) < n)).mp hn
  simpa [mul_comm, Real.exp_log (hZ n)] using (Real.exp_le_exp.mpr hlog.le)

/-- Turn the bounded-fibre estimate for a newly opened piece into its pressure increment. -/
theorem pressure_increment {Z Y : ℕ → ℝ} {p q M : ℝ} (L k : ℕ) (hM : 1 ≤ M)
    (hL : 0 < L) (hZ : ∀ n, 0 < Z n) (hY : ∀ n, 0 < Y n)
    (hp : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 p))
    (hq : Tendsto (fun n : ℕ => Real.log (Y n) / n) atTop (𝓝 q))
    (h : ∀ n, Y n ≤ M ^ (1+n/L+k) * Z n) : q ≤ p + Real.log M / L := by
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  apply pressure_le_of_log_bound (d := (1+k) * Real.log M) hp hq
  intro n
  have hl := Real.log_le_log (hY n) (h n)
  rw [Real.log_mul (pow_pos hm _).ne' (hZ n).ne', Real.log_pow] at hl
  have hquot : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / L := by
    apply (le_div_iff₀ (Nat.cast_pos.2 hL)).2
    exact_mod_cast Nat.div_mul_le_self n L
  push_cast at hl
  have hlog := mul_le_mul_of_nonneg_right hquot (Real.log_nonneg hM)
  linarith [show (n : ℝ) / L * Real.log M = n * (Real.log M / L) by ring]

/-- The counting form of Markov's inequality used for the uniform choice of words. -/
theorem half_card_of_mean_le {A : Type*} (s : Finset A) (V : A → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hV : ∀ w ∈ s, 0 ≤ V w) (hmean : ∑ w ∈ s, V w ≤ s.card * m) :
    (s.card : ℝ) ≤ 2 * ((s.filter fun w => V w ≤ 2*m).card : ℝ) := by
  classical
  let bad := s.filter fun w => ¬ V w ≤ 2*m
  let good := s.filter fun w => V w ≤ 2*m
  have hcount : (good.card : ℝ) + bad.card = s.card := by
    exact_mod_cast s.card_filter_add_card_filter_not (fun w => V w ≤ 2*m)
  change (s.card : ℝ) ≤ 2 * good.card
  rcases bad.eq_empty_or_nonempty with hb | hb
  · rw [hb] at hcount
    simp at hcount
    rw [← hcount]
    linarith [Nat.cast_nonneg good.card (α := ℝ)]
  · have hl : (bad.card : ℝ) * (2*m) < ∑ w ∈ bad, V w := by
      simpa using (Finset.sum_lt_sum_of_nonempty hb (f := fun _ => 2*m)
        fun w hw => lt_of_not_ge (Finset.mem_filter.mp hw).2)
    have hu : ∑ w ∈ bad, V w ≤ ∑ w ∈ s, V w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w hw _ => hV w hw
    by_contra! h
    have hh : (s.card : ℝ)*m ≤ bad.card*(2*m) := by
      nlinarith [mul_nonneg (show 0 ≤ 2*(bad.card:ℝ)-s.card by linarith) hm]
    linarith

/-- A lower bound on the recorded partition sum from retained full words, their lift
count and a lower bound for the weight of each of their records. -/
theorem retained_weight_bound {A B : Type*} [DecidableEq B] (s : Finset A) (t : Finset B)
    (f : A → B) (weight : B → ℝ) {N C h : ℝ} (hh : 0 ≤ h)
    (hhalf : N ≤ 2 * (s.card : ℝ)) (hf : ∀ a ∈ s, f a ∈ t)
    (hcard : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ C)
    (hw : ∀ b ∈ t, 0 ≤ weight b) (hwlo : ∀ a ∈ s, h ≤ weight (f a)) :
    N * h ≤ 2 * C * ∑ b ∈ t, weight b := by
  have hsum := sum_recorded_le_of_fibres s t f weight C hf hw hcard
  have hlo : (s.card : ℝ) * h ≤ ∑ a ∈ s, weight (f a) := by
    simpa using Finset.sum_le_sum hwlo
  nlinarith [mul_le_mul_of_nonneg_right hhalf hh]

/-- Exponential growth after discarding the ambiguous inputs. Here `N` is the size
of the chosen full subalphabet and `μ` the mass of the unmarked region. -/
theorem pressure_lower_of_retained_words {Z : ℕ → ℝ} {p N M r t μ : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hr : 0 < r) (hZ : ∀ n, 0 < Z n)
    (hp : Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 p))
    (hcount : ∀ n : ℕ, N ^ n * (r ^ t) ^ n ≤ 2 * M ^ (2 * (n:ℝ) * μ) * Z n) :
    Real.log (N * r ^ t) - 2 * μ * Real.log M ≤ p := by
  have hlog (n : ℕ) : (n:ℝ) * (Real.log (N*r^t)-2*μ*Real.log M) ≤
      Real.log (Z n) + Real.log 2 := by
    have h := Real.log_le_log (mul_pos (pow_pos hN _) (pow_pos (Real.rpow_pos_of_pos hr _) _))
      (hcount n)
    rw [Real.log_mul (pow_pos hN _).ne' (pow_pos (Real.rpow_pos_of_pos hr _) _).ne',
      Real.log_pow, Real.log_pow,
      Real.log_mul (mul_pos (by norm_num) (Real.rpow_pos_of_pos hM _)).ne' (hZ n).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hM _).ne', Real.log_rpow hM] at h
    rw [Real.log_mul hN.ne' (Real.rpow_pos_of_pos hr _).ne']
    linarith
  have hl := hp.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hl)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ ≤ Real.log (Z n)/n + Real.log 2/n
  rw [← add_div, le_div_iff₀ (Nat.cast_pos.2 hn)]
  simpa [mul_comm] using hlog n

/-- The selection of the finite marking from the partition estimates, before
moving the translations. The number of extra terminal letters may depend on the
newly marked piece. -/
theorem exists_finite_marking {Z S : ℕ → ℕ → ℝ} {p q μ : ℕ → ℝ} {M N r t gap : ℝ}
    {L : ℕ} (k : ℕ → ℕ) (hL : 0 < L) (hM : 1 ≤ M) (hN : 0 < N) (hr : 0 < r)
    (hZ : ∀ j n, 0 < Z j n) (hS : ∀ j n, 0 < S j n)
    (hp : ∀ j, Tendsto (fun n : ℕ => Real.log (Z j n) / n) atTop (𝓝 (p j)))
    (hq : ∀ j, Tendsto (fun n : ℕ => Real.log (S j n) / n) atTop (𝓝 (q j)))
    (hsub : ∀ j n, Z (j+1) n ≤ M ^ (1+n/L+k j) * Z j n)
    (hcount : ∀ j (n : ℕ), N ^ n * (r ^ t) ^ n ≤
      2 * M ^ (2*(n:ℝ)*μ j) * Z j n)
    (hcompare : ∀ j (n : ℕ), Z j n ≤ S j n * Real.exp (-(n:ℝ)*gap))
    (hμ : Tendsto μ atTop (𝓝 0)) (hfull : 0 < Real.log (N * r ^ t))
    (hstart : p 0 + Real.log M / L < 0) (hgap : Real.log M / L < gap) :
    ∃ j, 1 ≤ j ∧ -(Real.log M / L) ≤ p j ∧ p j < 0 ∧ 0 < q j := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  apply exists_before_crossing p q hstart (fun j => pressure_increment L (k j) hM hL
    (hZ j) (hZ (j+1)) (hp j) (hp (j+1)) (hsub j)) hgap
  · intro j
    have hl : p j ≤ q j + (-gap) := by
      apply pressure_le_of_log_bound (d := 0) (hq j) (hp j)
      intro n
      have h := Real.log_le_log (hZ j n) (hcompare j n)
      rw [Real.log_mul (hS j n).ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    linarith
  · have hlim : Tendsto (fun j => 2 * μ j * Real.log M) atTop (𝓝 0) := by
      simpa using (hμ.const_mul 2).mul_const (Real.log M)
    obtain ⟨j,hj⟩ := (hlim.eventually_lt_const hfull).exists
    exact ⟨j,(sub_pos.mpr hj).le.trans (pressure_lower_of_retained_words hN hpos hr
      (hZ j) (hp j) (hcount j))⟩
  · exact div_nonneg (Real.log_nonneg hM) (Nat.cast_nonneg _)

/-- Disjoint compact sets of symbolic addresses are distinguished by one common
finite lookahead. Apply this to the preimages of a clopen piece and its complement. -/
theorem exists_finite_lookahead {A : Type*} [TopologicalSpace A] [T2Space A]
    (P Q : Set (ℕ → A)) (hP : IsCompact P) (hQ : IsCompact Q) (hd : Disjoint P Q) :
    ∃ k : ℕ, ∀ x ∈ P, ∀ y ∈ Q, ∃ i < k, x i ≠ y i := by
  let V (n : ℕ) : Set ((ℕ → A) × (ℕ → A)) :=
    ⋃ i : Fin n, {z | z.1 i ≠ z.2 i}
  have hopen (n : ℕ) : IsOpen (V n) := isOpen_iUnion fun i =>
    isOpen_ne_fun ((continuous_apply (i:ℕ)).comp continuous_fst)
      ((continuous_apply (i:ℕ)).comp continuous_snd)
  have hcover : P ×ˢ Q ⊆ ⋃ n, V n := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hxy : x ≠ y := fun heq => Set.disjoint_left.mp hd hx (heq ▸ hy)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    exact Set.mem_iUnion.mpr ⟨i+1,Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩⟩
  have hmono : Monotone V := by
    intro m n hm z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨⟨i,i.isLt.trans_le hm⟩,hi⟩
  obtain ⟨k,hk⟩ := (hP.prod hQ).elim_directed_cover V hopen hcover hmono.directed_le
  refine ⟨k,fun x hx y hy => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hk (show (x,y) ∈ P ×ˢ Q from ⟨hx,hy⟩))
  exact ⟨i,i.isLt,hi⟩

/-- A frozen old word admits at most one choice outside its exceptional positions
and at most `M` choices at each exceptional position. -/
theorem card_refinements_le {A : Type*} [DecidableEq A] {n M : ℕ}
    (s : Finset (Fin n → A)) (E : Finset (Fin n)) (choices : Fin n → Finset A)
    (hchoices : ∀ w ∈ s, ∀ i, w i ∈ choices i)
    (hcard : ∀ i, (choices i).card ≤ if i ∈ E then M else 1) :
    s.card ≤ M ^ E.card := by
  classical
  calc
    s.card ≤ (Fintype.piFinset choices).card :=
      Finset.card_le_card fun w hw => Fintype.mem_piFinset.mpr (hchoices w hw)
    _ = _ := Fintype.card_piFinset _
    _ ≤ ∏ i : Fin n, (if i ∈ E then M else 1) := Finset.prod_le_prod fun i _ => hcard i
    _ = _ := by classical simp

/-- A countable disjoint family of clopen pieces covering the inactive points
outside the short-word fixed points. Each piece has the simultaneous return bound. -/
theorem exists_disjoint_return_cover {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    (s : Finset ι) (g : ι → X → X) (O : Set X) (hO : IsOpen O)
    (hcont : ∀ i ∈ s, Continuous (g i)) :
    ∃ W : ℕ → Set X, Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ n, IsClopen (W n) ∧ W n ⊆ O ∧ ∀ i ∈ s, Disjoint (g i '' W n) (W n)) ∧
      {x ∈ O | ∀ i ∈ s, g i x ≠ x} ⊆ ⋃ n, W n := by
  classical
  let K := {x ∈ O | ∀ i ∈ s, g i x ≠ x}
  rcases K.eq_empty_or_nonempty with he | he
  · refine ⟨fun _ => ∅, by simp [Pairwise], by simp [isClopen_empty], ?_⟩
    change K ⊆ _
    simp [he]
  have : Nonempty K := he.to_subtype
  choose U hc hx hsub hr using fun x : K => exists_clopen_no_return s g x O hO x.property.1
    hcont x.property.2
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof K).indexed_countable_subcover U
    (fun i => (hc i).isOpen) (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  let W := fun n => U (f n)
  refine ⟨disjointed W, disjoint_disjointed W, ?_, ?_⟩
  · intro n
    have hle := disjointed_le W n
    refine ⟨?_,hle.trans (hsub (f n)),fun i hi => (hr (f n) i hi).mono (Set.image_mono hle) hle⟩
    rw [disjointed_apply]
    apply (hc _).diff
    induction (Finset.Iio n) using Finset.induction_on with
    | empty => simp [isClopen_empty]
    | insert a s ha ih => simpa [Finset.sup_insert] using (hc (f a)).union ih
  · rwa [iUnion_disjointed]

/-- A smooth plateau for a closed piece of a real interval. Both the region where
it equals one and the complement of its closed support have the required open margins. -/
theorem exists_smooth_plateau_inside (W O : Set ℝ) (hW : IsClosed W)
    (hO : IsOpen O) (hsub : W ⊆ O) :
    ∃ (χ : ℝ → ℝ) (V : Set ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧
      Set.range χ ⊆ Set.Icc 0 1 ∧ IsOpen V ∧ W ⊆ V ∧
      (∀ x ∈ V, χ x = 1) ∧ closure (Function.support χ) ⊆ O := by
  obtain ⟨U,hU,hWU,hcU⟩ := normal_exists_closure_subset hW hO hsub
  obtain ⟨V,hV,hWV,hcV⟩ := normal_exists_closure_subset hW hU hWU
  obtain ⟨χ,hχ,hr,hs,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU isClosed_closure hcV
  exact ⟨χ,V,hχ,hr,hV,hWV,fun x hx => (hone x).mp (subset_closure hx),hs ▸ hcU⟩

section Refinement

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- All admissible refinements of one fixed recorded prefix. -/
noncomputable def prefixFibre (Y : Set (ℕ → B)) (erase : B → A) {n : ℕ} (u : Fin n → A) :
    Finset (Fin n → B) :=
  Finset.univ.filter fun v => Occurs Y v ∧ (∀ i, erase (v i) = u i)

omit [Fintype A] in
/-- Marking one more physical piece has at most `M ^ (n/L+1+k)` lifts per old word.
The last `k` positions are counted separately because their gate memberships may
depend on letters beyond the end of the old word. -/
theorem prefixFibre_card_le (X : Set (ℕ → A)) (Y : Set (ℕ → B)) (erase : B → A)
    (old : A → B) (gate : (ℕ → A) → ℕ → Prop) (L k M : ℕ) (hL : 0 < L) (hM : 1 ≤ M)
    (hπ : ∀ y ∈ Y, erase ∘ y ∈ X)
    (hfibre : ∀ a, (Finset.univ.filter fun b => erase b = a).card ≤ M)
    (hforced : ∀ y ∈ Y, ∀ i, ¬gate (erase ∘ y) i → y i = old (erase (y i)))
    (hlook : ∀ x ∈ X, ∀ z ∈ X, ∀ i, (∀ j : Fin k, x (i+1+j) = z (i+1+j)) →
      (gate x i ↔ gate z i))
    (hgap : ∀ x ∈ X, ∀ i j, gate x i → gate x j → i < j → i+L ≤ j)
    {n : ℕ} (u : Fin n → A) (hu : Occurs X u) :
    (prefixFibre Y erase u).card ≤ M ^ (1+n/L+k) := by
  classical
  obtain ⟨x,hx,hux⟩ := hu
  let T := Finset.univ.filter fun i : Fin n => gate x i
  let R := Finset.univ.filter fun i : Fin n => n ≤ i.val+k
  let E := T ∪ R
  have hT : T.card ≤ n/L+1 := Gaps.card_le_of_gap hL T (fun i hi j hj h =>
    hgap x hx i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h)
  have hR : R.card ≤ k := by
    calc
      R.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin n => n-1-i.val)
        · intro i hi
          have hh := (Finset.mem_filter.mp hi).2
          simp only [Finset.coe_range,Set.mem_Iio]
          omega
        · intro i hi j hj hij
          apply Fin.ext
          change n-1-i.val=n-1-j.val at hij
          omega
      _ = _ := Finset.card_range k
  have hE : E.card ≤ 1+n/L+k := by
    have := Finset.card_union_le T R
    dsimp [E]
    omega
  let choices (i : Fin n) : Finset B := if i ∈ E then Finset.univ.filter
    (fun b => erase b = u i) else {old (u i)}
  refine (card_refinements_le (prefixFibre Y erase u) E choices ?_ ?_).trans
    (Nat.pow_le_pow_right hM hE)
  · intro v hv i
    obtain ⟨⟨y,hy,hyv⟩,hvu⟩ := (Finset.mem_filter.mp hv).2
    by_cases he : i ∈ E
    · simpa [choices,he] using hvu i
    · have hni : i ∉ R := fun hi => he (Finset.mem_union_right _ hi)
      have hnt : i ∉ T := fun hi => he (Finset.mem_union_left _ hi)
      have hstay : i.val+k<n := by simpa [R] using hni
      have hnmark : ¬gate x i := by simpa [T] using hnt
      have hnnew : ¬gate (erase ∘ y) i := by
        rw [← hlook x hx (erase ∘ y) (hπ y hy) i ?_]
        · exact hnmark
        · intro j
          let l : Fin n := ⟨i.val+1+j.val,by omega⟩
          exact (hux l).trans ((hvu l).symm.trans (congrArg erase (hyv l).symm))
      have heq := hforced y hy i hnnew
      rw [hyv i,hvu i] at heq
      simpa [choices,he] using heq
  · intro i
    by_cases he : i ∈ E <;> simp [choices,he,hfibre]

open Classical in
/-- The finite prefix language at one level. -/
noncomputable def prefixes (X : Set (ℕ → A)) (n : ℕ) : Finset (Fin n → A) :=
  Finset.univ.filter fun u => Occurs X u

omit [DecidableEq A] in
theorem part_eq_sum_prefixes (X : Set (ℕ → A)) (w : List A → ℝ) (n : ℕ) :
    part X w n = ∑ u ∈ prefixes X n, w (List.ofFn u) := by
  classical
  simp [part,prefixes,Finset.sum_filter]

omit [DecidableEq B] in
/-- A finite-language fibre estimate bounds the actual recorded partition sums. -/
theorem part_le_of_prefixFibre (X : Set (ℕ → A)) (Y : Set (ℕ → B)) (erase : B → A)
    (hπ : ∀ y ∈ Y, erase ∘ y ∈ X) (w : List A → ℝ) (hw : ∀ v, 0 ≤ w v)
    (n C : ℕ) (hC : ∀ u : Fin n → A, Occurs X u → (prefixFibre Y erase u).card ≤ C) :
    part Y (fun v => w (v.map erase)) n ≤ (C:ℝ) * part X w n := by
  classical
  let f := fun (v : Fin n → B) i => erase (v i)
  have hf : ∀ v ∈ prefixes Y n, f v ∈ prefixes X n := by
    intro v hv
    obtain ⟨y,hy,heq⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,erase ∘ y,hπ y hy,fun i => congrArg erase (heq i)⟩
  have hcard (u : Fin n → A) (hu : u ∈ prefixes X n) :
      ((((prefixes Y n).filter fun v => f v = u).card : ℕ) : ℝ) ≤ C := by
    have he : ((prefixes Y n).filter fun v => f v = u) = prefixFibre Y erase u := by
      ext v
      simp [prefixes,prefixFibre,f,funext_iff]
    rw [he]
    exact_mod_cast hC u (Finset.mem_filter.mp hu).2
  rw [part_eq_sum_prefixes,part_eq_sum_prefixes]
  simpa [f,List.map_ofFn,Function.comp_def] using sum_recorded_le_of_fibres
    (prefixes Y n) (prefixes X n) f (fun u => w (List.ofFn u)) C hf (fun u _ => hw _) hcard

end Refinement

/-- Take the first piece through the prescribed input before choosing the remaining
disjoint return cover. -/
theorem exists_return_cover_through {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    (s : Finset ι) (g : ι → X → X) (O : Set X) (hO : IsOpen O) (x : X) (hx : x ∈ O)
    (hfix : ∀ i ∈ s, g i x ≠ x) (hc : ∀ i ∈ s, Continuous (g i)) :
    ∃ W : ℕ → Set X, x ∈ W 0 ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      (∀ n, IsClopen (W n) ∧ W n ⊆ O ∧ ∀ i ∈ s, Disjoint (g i '' W n) (W n)) ∧
      {y ∈ O | ∀ i ∈ s, g i y ≠ y} ⊆ ⋃ n, W n := by
  classical
  obtain ⟨V,hV,hxV,hVO,hret⟩ := exists_clopen_no_return s g x O hO hx hc hfix
  obtain ⟨W,hdis,hW,hcover⟩ := exists_disjoint_return_cover s g (O \ V) (hO.sdiff hV.isClosed) hc
  let Z : ℕ → Set X := Nat.rec V fun n _ => W n
  refine ⟨Z,hxV,?_,?_,?_⟩
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j => exact Set.disjoint_left.mpr fun y hy hz => ((hW j).2.1 hz).2 hy
    | succ i =>
      cases j with
      | zero => exact Set.disjoint_left.mpr fun y hy hz => ((hW i).2.1 hy).2 hz
      | succ j => exact hdis (fun e => hij (congrArg Nat.succ e))
  · intro n
    cases n with
    | zero => exact ⟨hV,hVO,hret⟩
    | succ n => exact ⟨(hW n).1,fun y hy => ((hW n).2.1 hy).1,(hW n).2.2⟩
  · intro y hy
    by_cases hyV : y ∈ V
    · exact Set.mem_iUnion.mpr ⟨0,hyV⟩
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hcover ⟨⟨hy.1,hyV⟩,hy.2⟩)
      exact Set.mem_iUnion.mpr ⟨n+1,hn⟩

end SmoothDimensionDrop.RecordedPressure
