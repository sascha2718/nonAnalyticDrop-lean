module

public import SmoothDimensionDrop.BumpDefs
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# The inductive bump construction and its limit

The inductive construction of Section 3.1 and its limit, from the one-step property.

Stage `n` treats the `n`-th pair of an enumeration of all pairs of distinct words. It applies
the step property with room `τ_n` at most half of the budget `ε_n`, and the stability property
fixes the next budget `ε_{n+1} ≤ ε_n / 2` so small that the separation and the non-return
conditions of stage `n` survive every later change of size at most `ε_{n+1}`. The increments
after stage `n` sum to at most `ε_{n+1}`, so the limit keeps all of them.
-/

namespace SmoothDimensionDrop.Bumps

open Set Filter
open scoped ContDiff

namespace BumpLimit

variable {ι : Type*} {m : ℕ}

/-- Pairs of distinct words over the extended alphabet. -/
abbrev Pair (ι : Type*) (m : ℕ) : Type _ :=
  {p : List (ι ⊕ Fin m) × List (ι ⊕ Fin m) // p.1 ≠ p.2}

/-- The data of the construction: the system, the set of separating points, the thresholds,
the length factor and an enumeration of the pairs of distinct words, with the step and
stability properties below the threshold. -/
structure Data (ι : Type*) (m : ℕ) where
  /-- The original maps. -/
  f : ι → ℝ → ℝ
  /-- The word whose copies are perturbed. -/
  v : List ι
  /-- The set containing the separating points. -/
  K' : Set ℝ
  /-- The stability threshold. -/
  δs : ℝ
  /-- The size of the final perturbation. -/
  δ₀ : ℝ
  /-- The length factor of the non-return conditions. -/
  L : ℕ
  /-- The enumeration of the pairs of distinct words. -/
  e : ℕ → Pair ι m
  step : StepProperty f v m K' δs
  pos : 0 < δ₀
  le : δ₀ ≤ δs

/-- A state of the construction: the current perturbation `b`, the budget `ε`, and the support
`U` and the separating point `x` chosen at the last stage. -/
structure State (m : ℕ) where
  /-- The current perturbation. -/
  b : Fin m → ℝ → ℝ
  /-- The budget for all later changes. -/
  ε : ℝ
  /-- The support chosen at the last stage. -/
  U : Set ℝ
  /-- The separating point chosen at the last stage. -/
  x : ℝ

/-- The room of the step at stage `n`: at most half of the budget and at most `exp (-(n+1)²)`. -/
noncomputable def State.τ (s : State m) (n : ℕ) : ℝ :=
  min (s.ε / 2) (Real.exp (-((n : ℝ) + 1) ^ 2))

/-- The invariant of a state: the perturbation is admissible with size `δ₀ - ε` and the budget
`ε` is positive. -/
def StateInv (δ₀ : ℝ) (s : State m) : Prop :=
  Adm (δ₀ - s.ε) s.b ∧ 0 < s.ε

/-- The state `t` arises from `s` at stage `n`: it satisfies the invariant, at least halves the
budget, changes the perturbation by at most `τ_n` in `C^{n+1}` and only on a set `U` of diameter
at most `τ_n`, and its separation and non-return conditions for the `n`-th pair survive every
admissible change of size at most the new budget. -/
def Next (D : Data ι m) (n : ℕ) (s t : State m) : Prop :=
  StateInv D.δ₀ t ∧ t.ε ≤ s.ε / 2 ∧
    (∀ j, ∀ i ≤ n + 1, ∀ y, |iteratedDeriv i (fun z => t.b j z - s.b j z) y| ≤ s.τ n) ∧
    (∀ j y, y ∉ t.U → t.b j y = s.b j y) ∧
    (∀ y ∈ t.U, ∀ z ∈ t.U, |y - z| ≤ s.τ n) ∧ t.x ∈ D.K' ∧
    ∀ b'' : Fin m → ℝ → ℝ, Adm D.δs b'' → (∀ j y, |b'' j y - t.b j y| ≤ t.ε) →
      wordMap (ext D.f D.v b'') (D.e n).1.1 t.x ≠ wordMap (ext D.f D.v b'') (D.e n).1.2 t.x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < 2 ^ (n + 1) * D.L →
        Disjoint (wordMap (ext D.f D.v b'') h '' t.U) t.U

/-- One stage of the construction preserves the invariant. -/
theorem exists_next {D : Data ι m} {s : State m} (hs : StateInv D.δ₀ s)
    (n : ℕ) : ∃ t, Next D n s t := by
  obtain ⟨hadm, hε⟩ := hs
  have hτ : 0 < s.τ n := lt_min (by linarith) (Real.exp_pos _)
  have hτε : s.τ n ≤ s.ε / 2 := min_le_left _ _
  have hle : D.δ₀ - s.ε + s.τ n ≤ D.δs := by linarith [D.le]
  obtain ⟨b', U, x, hadm', hder, hout, hU, hUI, hdiam, hx, hsep, hdisj⟩ := D.step.1 s.b _ (s.τ n)
    hadm hτ hle (D.e n).1.1 (D.e n).1.2 (D.e n).2 (2 ^ (n + 1) * D.L) (n + 1)
  obtain ⟨δ', hδ', hst⟩ := D.step.2 b' U x (D.e n).1.1 (D.e n).1.2 (2 ^ (n + 1) * D.L)
    (adm_mono hadm' hle) hU hUI hx hsep hdisj
  have hmin := min_le_left (s.ε / 2) δ'
  refine ⟨⟨b', min (s.ε / 2) δ', U, x⟩, ⟨adm_mono hadm' ?_, lt_min (by linarith) hδ'⟩,
    hmin, hder, hout, hdiam, hx, fun b'' hb'' hclose =>
      hst b'' hb'' fun j y => (hclose j y).trans (min_le_right _ _)⟩
  dsimp only
  linarith

open Classical in
/-- The state after `n` stages, starting from no perturbation and budget `δ₀`. -/
noncomputable def stage (D : Data ι m) : ℕ → State m
  | 0 => ⟨fun _ _ => 0, D.δ₀, ∅, 0⟩
  | n + 1 => if h : ∃ t, Next D n (stage D n) t then h.choose else stage D n

variable (D : Data ι m)

theorem inv_stage : ∀ n, StateInv D.δ₀ (stage D n)
  | 0 => ⟨fun _ => ⟨contDiff_const, fun _ _ => rfl, fun _ => by simp [stage],
      fun _ => by simp [stage]⟩, D.pos⟩
  | n + 1 => by
    have h := exists_next (inv_stage n) n
    rw [stage, dite_eq_left h]
    exact h.choose_spec.1

theorem next_stage (n : ℕ) : Next D n (stage D n) (stage D (n + 1)) := by
  have h := exists_next (inv_stage D n) n
  rw [stage, dite_eq_left h]
  exact h.choose_spec

theorem adm_stage (n : ℕ) : Adm D.δ₀ (stage D n).b := by
  obtain ⟨h, hε⟩ := inv_stage D n
  exact adm_mono h (by linarith)

theorem eps_add_le (a : ℕ) : ∀ i, (stage D (i + a)).ε ≤ (stage D a).ε / 2 ^ i
  | 0 => by simp
  | i + 1 => by
    have h1 := (next_stage D (i + a)).2.1
    have h2 := eps_add_le a i
    rw [Nat.add_right_comm, pow_succ, ← div_div]
    linarith

theorem tau_tail_le (a i : ℕ) : (stage D (i + a)).τ (i + a) ≤ (stage D a).ε / 2 / 2 ^ i := by
  have := eps_add_le D a i
  rw [div_right_comm]
  exact (min_le_left _ _).trans (by linarith)

theorem tau_le_geom (n : ℕ) : (stage D n).τ n ≤ D.δ₀ / 2 / 2 ^ n := by
  simpa [stage] using tau_tail_le D 0 n

/-- The increment of the `j`-th perturbation at stage `n`. -/
noncomputable def incr (j : Fin m) (n : ℕ) (z : ℝ) : ℝ :=
  (stage D (n + 1)).b j z - (stage D n).b j z

/-- The limiting perturbation: the sum of all increments. -/
noncomputable def lim (j : Fin m) : ℝ → ℝ :=
  fun z => ∑' n, incr D j n z

theorem abs_iteratedDeriv_incr_le (j : Fin m) {i n : ℕ} (hi : i ≤ n + 1)
    (y : ℝ) : |iteratedDeriv i (incr D j n) y| ≤ (stage D n).τ n :=
  (next_stage D n).2.2.1 j i hi y

theorem abs_incr_le_tau (j : Fin m) (n : ℕ) (y : ℝ) : |incr D j n y| ≤ (stage D n).τ n := by
  simpa using abs_iteratedDeriv_incr_le D j (Nat.zero_le _) y

theorem abs_incr_le (j : Fin m) (n : ℕ) (y : ℝ) : |incr D j n y| ≤ D.δ₀ / 2 / 2 ^ n :=
  (abs_incr_le_tau D j n y).trans (tau_le_geom D n)

theorem summable_incr (j : Fin m) (y : ℝ) : Summable fun n => incr D j n y :=
  Summable.of_norm_bounded (E := ℝ) (hasSum_geometric_two' D.δ₀).summable fun n =>
    abs_incr_le D j n y

/-- The limit differs from the perturbation after stage `n + 1` by at most the budget
`ε_{n+1}`. -/
theorem abs_lim_sub_le (j : Fin m) (n : ℕ) (y : ℝ) :
    |lim D j y - (stage D (n + 1)).b j y| ≤ (stage D (n + 1)).ε := by
  have h := Finset.sum_range_sub (fun i => (stage D i).b j y) (n + 1)
  rw [lim, ← (summable_incr D j y).sum_add_tsum_nat_add (n + 1)]
  simp only [incr] at h ⊢
  rw [h, show (stage D 0).b j y = 0 from rfl, sub_zero, add_sub_cancel_left]
  refine tsum_of_norm_bounded (E := ℝ) (hasSum_geometric_two' _) fun i => ?_
  exact (abs_incr_le_tau D j (i + (n + 1)) y).trans (tau_tail_le D (n + 1) i)

/-- The limiting perturbation is admissible with size `δ₀`. -/
theorem adm_lim : Adm D.δ₀ (lim D) := by
  intro j
  have hc (n : ℕ) : ContDiff ℝ ∞ (incr D j n) :=
    (adm_stage D (n + 1) j).1.sub (adm_stage D n j).1
  have hu (n : ℕ) (z : ℝ) : ‖deriv (incr D j n) z‖ ≤ D.δ₀ / 2 / 2 ^ n := by
    rw [← iteratedDeriv_one]
    exact (abs_iteratedDeriv_incr_le D j (by omega) z).trans (tau_le_geom D n)
  refine ⟨?_, fun y hy => by simp [lim, incr, fun n => (adm_stage D n j).2.1 y hy], fun y => ?_,
    fun y => ?_⟩ <;> unfold lim
  · refine contDiff_tsum_of_eventually (v := fun _ n => D.δ₀ / 2 / 2 ^ n) hc
      (fun _ _ => (hasSum_geometric_two' _).summable) fun k _ => ?_
    rw [Nat.cofinite_eq_atTop]
    refine eventually_atTop.2 ⟨k, fun n hn x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (abs_iteratedDeriv_incr_le D j (by omega) x).trans (tau_le_geom D n)
  · exact tsum_of_norm_bounded (f := fun n => incr D j n y) (hasSum_geometric_two' D.δ₀)
      fun n => abs_incr_le D j n y
  · rw [deriv_tsum_apply (g := incr D j) (hasSum_geometric_two' D.δ₀).summable
      (fun n => (hc n).differentiable (by simp)) hu (summable_incr D j 0) y]
    exact tsum_of_norm_bounded (hasSum_geometric_two' D.δ₀) fun n => hu n y

end BumpLimit

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ → ℝ} {K' : Set ℝ}

open BumpLimit in
/-- Iterating the step over all pairs of distinct words gives limiting perturbations and
supports `U_n` with the properties of Section 3.1: the perturbations vanish outside the
supports, `diam U_n ≤ exp (-(n+1)²)`, the short returns (3.2) are excluded, and every pair
of distinct words is separated at a point of `K'`. -/
theorem exists_limit {v : List ι} {m : ℕ} {δs : ℝ} (hstep : StepProperty f v m K' δs)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀s : δ₀ ≤ δs) (L : ℕ) :
    ∃ (b : Fin m → ℝ → ℝ) (U : ℕ → Set ℝ), Adm δ₀ b ∧ (∀ j x, x ∉ ⋃ n, U n → b j x = 0) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) ∧
      (∀ n (h : List (ι ⊕ Fin m)), h ≠ [] → h.length < 2 ^ (n + 1) * L →
        Disjoint (wordMap (ext f v b) h '' U n) (U n)) ∧
      ∀ u w : List (ι ⊕ Fin m), u ≠ w →
        ∃ x ∈ K', wordMap (ext f v b) u x ≠ wordMap (ext f v b) w x := by
  have : Nonempty (Pair ι m) := ⟨⟨([], [Sum.inl (Classical.arbitrary ι)]), by simp⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Pair ι m)
  let D : Data ι m := ⟨f, v, K', δs, δ₀, L, e, hstep, hδ₀, hδ₀s⟩
  have hst (n : ℕ) := (next_stage D n).2.2.2.2.2.2 _ (adm_mono (adm_lim D) hδ₀s)
    fun j y => abs_lim_sub_le D j n y
  refine ⟨BumpLimit.lim D, fun n => (stage D (n + 1)).U, adm_lim D, fun j x hx => ?_,
    fun n x hx y hy => ((next_stage D n).2.2.2.2.1 x hx y hy).trans (min_le_right _ _),
    fun n h hh hlen => (hst n).2 h hh hlen, fun u w huw => ?_⟩
  · simp [BumpLimit.lim, incr,
      fun n => (next_stage D n).2.2.2.1 j x fun h => hx (mem_iUnion.2 ⟨n, h⟩)]
  · obtain ⟨n, hn⟩ : ∃ n, D.e n = ⟨(u, w), huw⟩ := he _
    have h := (hst n).1
    rw [hn] at h
    exact ⟨_, (next_stage D n).2.2.2.2.2.1, h⟩

end SmoothDimensionDrop.Bumps
