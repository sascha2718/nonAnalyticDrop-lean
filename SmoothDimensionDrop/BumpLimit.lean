module

public import SmoothDimensionDrop.BumpDefs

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

open Set Filter Topology
open scoped ContDiff

namespace BumpLimit

variable {ι : Type*} {m : ℕ}

/-- Admissibility is monotone in the size bound. -/
theorem adm_mono {δ δ' : ℝ} {b : Fin m → ℝ → ℝ} (h : Adm δ b) (hδ : δ ≤ δ') : Adm δ' b :=
  fun j => ⟨(h j).1, (h j).2.1, fun x => ((h j).2.2.1 x).trans hδ,
    fun x => ((h j).2.2.2 x).trans hδ⟩

/-- The zero perturbation is admissible with size `0`. -/
theorem adm_zero : Adm (m := m) 0 fun _ _ => 0 :=
  fun _ => ⟨contDiff_const, fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩

/-- A telescoping series whose partial sums are bounded by `C` in absolute value has sum
bounded by `C`. -/
theorem abs_tsum_telescope_le {g : ℕ → ℝ} {C : ℝ} (hs : Summable fun n => g (n + 1) - g n)
    (h0 : g 0 = 0) (hC : ∀ n, |g n| ≤ C) : |∑' n, (g (n + 1) - g n)| ≤ C := by
  have h := hs.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub, h0, sub_zero] at h
  exact le_of_tendsto' h.abs hC

/-- Pairs of distinct words over the extended alphabet. -/
abbrev Pair (ι : Type*) (m : ℕ) : Type _ :=
  {p : List (ι ⊕ Fin m) × List (ι ⊕ Fin m) // p.1 ≠ p.2}

/-- The data of the construction: the system, the set of separating points, the thresholds,
the length factor and an enumeration of the pairs of distinct words. -/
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

/-- The hypotheses of the construction. -/
structure Data.Good (D : Data ι m) : Prop where
  step : StepProperty D.f D.v m D.K' D.δs
  stab : StabProperty D.f D.v m D.δs
  sub : D.K' ⊆ I
  pos : 0 < D.δ₀
  le : D.δ₀ ≤ D.δs

/-- A state of the construction: the current perturbation `b` of size `δ`, the budget `ε`,
and the support `U` and the separating point `x` chosen at the last stage. -/
structure State (m : ℕ) where
  /-- The current perturbation. -/
  b : Fin m → ℝ → ℝ
  /-- The size of the current perturbation. -/
  δ : ℝ
  /-- The budget for all later changes. -/
  ε : ℝ
  /-- The support chosen at the last stage. -/
  U : Set ℝ
  /-- The separating point chosen at the last stage. -/
  x : ℝ

/-- The room of the step at stage `n`: at most half of the budget and at most `exp (-(n+1)²)`. -/
noncomputable def State.τ (s : State m) (n : ℕ) : ℝ :=
  min (s.ε / 2) (Real.exp (-((n : ℝ) + 1) ^ 2))

/-- The invariant of a state: the perturbation is admissible with size `δ`, the budget is
positive, and `δ + ε ≤ δ₀`. -/
def StateInv (δ₀ : ℝ) (s : State m) : Prop :=
  Adm s.δ s.b ∧ 0 < s.ε ∧ s.δ + s.ε ≤ δ₀

/-- The state `t` arises from `s` at stage `n`: it satisfies the invariant, at least halves the
budget, changes the perturbation by at most `τ_n` in `C^n` and only on a set `U` of diameter at
most `τ_n`, and its separation and non-return conditions for the `n`-th pair survive every
admissible change of size at most the new budget. -/
def Next (D : Data ι m) (n : ℕ) (s t : State m) : Prop :=
  StateInv D.δ₀ t ∧ t.ε ≤ s.ε / 2 ∧
    (∀ j, ∀ i ≤ n, ∀ y, |iteratedDeriv i (fun z => t.b j z - s.b j z) y| ≤ s.τ n) ∧
    (∀ j y, y ∉ t.U → t.b j y = s.b j y) ∧
    (∀ y ∈ t.U, ∀ z ∈ t.U, |y - z| ≤ s.τ n) ∧ t.x ∈ D.K' ∧
    ∀ b'' : Fin m → ℝ → ℝ, Adm D.δs b'' → (∀ j y, |b'' j y - t.b j y| ≤ t.ε) →
      wordMap (ext D.f D.v b'') (D.e n).1.1 t.x ≠ wordMap (ext D.f D.v b'') (D.e n).1.2 t.x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < 2 ^ (n + 1) * D.L →
        Disjoint (wordMap (ext D.f D.v b'') h '' t.U) t.U

/-- One stage of the construction preserves the invariant. -/
theorem exists_next {D : Data ι m} (hD : D.Good) {s : State m} (hs : StateInv D.δ₀ s)
    (n : ℕ) : ∃ t, Next D n s t := by
  obtain ⟨hadm, hε, hδε⟩ := hs
  have hτ : 0 < s.τ n := lt_min (by linarith) (Real.exp_pos _)
  have hτε : s.τ n ≤ s.ε / 2 := min_le_left _ _
  have hle : s.δ + s.τ n ≤ D.δs := by linarith [hD.le]
  obtain ⟨b', U, x, hadm', hder, hout, hU, hUsub, hdiam, hx, hsep, hdisj⟩ :=
    hD.step s.b s.δ (s.τ n) hadm hτ hle (D.e n).1.1 (D.e n).1.2 (D.e n).2 (2 ^ (n + 1) * D.L) n
  obtain ⟨δ', hδ', hst⟩ := hD.stab b' U x (D.e n).1.1 (D.e n).1.2 (2 ^ (n + 1) * D.L)
    (adm_mono hadm' hle) hU hUsub (hD.sub hx) hsep hdisj
  have hmin := min_le_left (s.ε / 2) δ'
  refine ⟨⟨b', s.δ + s.τ n, min (s.ε / 2) δ', U, x⟩, ⟨hadm', lt_min (by linarith) hδ', ?_⟩,
    hmin, hder, hout, hdiam, hx, fun b'' hb'' hclose =>
      hst b'' hb'' fun j y => (hclose j y).trans (min_le_right _ _)⟩
  dsimp only
  linarith

/-- The initial state: no perturbation and budget `δ₀`. -/
def initial (δ₀ : ℝ) : State m := ⟨fun _ _ => 0, 0, δ₀, ∅, 0⟩

theorem inv_initial {δ₀ : ℝ} (h : 0 < δ₀) : StateInv δ₀ (initial (m := m) δ₀) :=
  ⟨adm_zero, h, by simp [initial]⟩

open Classical in
/-- The state after `n` stages. -/
noncomputable def stage (D : Data ι m) : ℕ → State m
  | 0 => initial D.δ₀
  | n + 1 => if h : ∃ t, Next D n (stage D n) t then h.choose else stage D n

variable {D : Data ι m}

theorem inv_stage (hD : D.Good) : ∀ n, StateInv D.δ₀ (stage D n)
  | 0 => inv_initial hD.pos
  | n + 1 => by
    have h := exists_next hD (inv_stage hD n) n
    rw [stage, dite_eq_left h]
    exact h.choose_spec.1

theorem next_stage (hD : D.Good) (n : ℕ) : Next D n (stage D n) (stage D (n + 1)) := by
  have h := exists_next hD (inv_stage hD n) n
  rw [stage, dite_eq_left h]
  exact h.choose_spec

theorem stage_zero_b (j : Fin m) (y : ℝ) : (stage D 0).b j y = 0 := rfl

theorem adm_stage (hD : D.Good) (n : ℕ) : Adm D.δ₀ (stage D n).b := by
  obtain ⟨h, hε, hle⟩ := inv_stage hD n
  exact adm_mono h (by linarith)

theorem eps_add_le (hD : D.Good) (a : ℕ) : ∀ k, (stage D (a + k)).ε ≤ (stage D a).ε / 2 ^ k
  | 0 => by simp
  | k + 1 => by
    have h1 := (next_stage hD (a + k)).2.1
    have h2 := eps_add_le hD a k
    rw [← add_assoc, pow_succ, ← div_div]
    linarith

theorem tau_tail_le (hD : D.Good) (a i : ℕ) :
    (stage D (i + a)).τ (i + a) ≤ (stage D a).ε / 2 / 2 ^ i := by
  have h1 : (stage D (i + a)).τ (i + a) ≤ (stage D (i + a)).ε / 2 := min_le_left _ _
  have h2 := eps_add_le hD a i
  rw [add_comm a i] at h2
  rw [div_right_comm]
  linarith

theorem tau_le_geom (hD : D.Good) (n : ℕ) : (stage D n).τ n ≤ D.δ₀ / 2 / 2 ^ n := by
  have h := tau_tail_le hD 0 n
  rw [add_zero] at h
  exact h

/-- The increment of the `j`-th perturbation at stage `n`. -/
noncomputable def incr (D : Data ι m) (j : Fin m) (n : ℕ) (z : ℝ) : ℝ :=
  (stage D (n + 1)).b j z - (stage D n).b j z

/-- The limiting perturbation: the sum of all increments. -/
noncomputable def lim (D : Data ι m) (j : Fin m) (z : ℝ) : ℝ :=
  ∑' n, incr D j n z

theorem abs_iteratedDeriv_incr_le (hD : D.Good) (j : Fin m) {i n : ℕ} (hi : i ≤ n) (y : ℝ) :
    |iteratedDeriv i (incr D j n) y| ≤ (stage D n).τ n :=
  (next_stage hD n).2.2.1 j i hi y

theorem abs_incr_le_tau (hD : D.Good) (j : Fin m) (n : ℕ) (y : ℝ) :
    |incr D j n y| ≤ (stage D n).τ n := by
  simpa using abs_iteratedDeriv_incr_le hD j (Nat.zero_le n) y

theorem abs_incr_le (hD : D.Good) (j : Fin m) (n : ℕ) (y : ℝ) :
    |incr D j n y| ≤ D.δ₀ / 2 / 2 ^ n :=
  (abs_incr_le_tau hD j n y).trans (tau_le_geom hD n)

theorem summable_incr (hD : D.Good) (j : Fin m) (y : ℝ) : Summable fun n => incr D j n y :=
  Summable.of_norm_bounded (E := ℝ) (hasSum_geometric_two' D.δ₀).summable fun n =>
    abs_incr_le hD j n y

theorem sum_range_incr (j : Fin m) (N : ℕ) (y : ℝ) :
    ∑ n ∈ Finset.range N, incr D j n y = (stage D N).b j y := by
  rw [show (stage D N).b j y = (stage D N).b j y - (stage D 0).b j y by
    rw [stage_zero_b, sub_zero]]
  exact Finset.sum_range_sub (fun n => (stage D n).b j y) N

theorem lim_sub_eq (hD : D.Good) (j : Fin m) (n : ℕ) (y : ℝ) :
    lim D j y - (stage D n).b j y = ∑' i, incr D j (i + n) y := by
  rw [lim, ← (summable_incr hD j y).sum_add_tsum_nat_add n, sum_range_incr, add_sub_cancel_left]

/-- The limit differs from the perturbation after stage `n + 1` by at most the budget
`ε_{n+1}`. -/
theorem abs_lim_sub_le (hD : D.Good) (j : Fin m) (n : ℕ) (y : ℝ) :
    |lim D j y - (stage D (n + 1)).b j y| ≤ (stage D (n + 1)).ε := by
  rw [lim_sub_eq hD]
  refine tsum_of_norm_bounded (E := ℝ) (f := fun i => incr D j (i + (n + 1)) y)
    (hasSum_geometric_two' _) fun i => ?_
  exact (abs_incr_le_tau hD j (i + (n + 1)) y).trans (tau_tail_le hD (n + 1) i)

theorem contDiff_lim (hD : D.Good) (j : Fin m) : ContDiff ℝ ∞ (lim D j) := by
  have hf : ∀ n, ContDiff ℝ ∞ (incr D j n) := fun n =>
    (adm_stage hD (n + 1) j).1.sub (adm_stage hD n j).1
  refine contDiff_tsum_of_eventually (v := fun _ n => D.δ₀ / 2 / 2 ^ n) hf
    (fun _ _ => (hasSum_geometric_two' _).summable) fun k _ => ?_
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.2 ⟨k, fun n hn x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (abs_iteratedDeriv_incr_le hD j hn x).trans (tau_le_geom hD n)

theorem abs_lim_le (hD : D.Good) (j : Fin m) (y : ℝ) : |lim D j y| ≤ D.δ₀ :=
  abs_tsum_telescope_le (g := fun n => (stage D n).b j y) (summable_incr hD j y) rfl
    fun n => (adm_stage hD n j).2.2.1 y

theorem abs_deriv_lim_le (hD : D.Good) (j : Fin m) (y : ℝ) : |deriv (lim D j) y| ≤ D.δ₀ := by
  have hδ := hD.pos
  have hdiff : ∀ n, Differentiable ℝ ((stage D n).b j) := fun n =>
    (adm_stage hD n j).1.differentiable (by simp)
  have hd : ∀ n z, deriv (incr D j n) z =
      deriv ((stage D (n + 1)).b j) z - deriv ((stage D n).b j) z := fun n z =>
    deriv_fun_sub (hdiff (n + 1) z) (hdiff n z)
  have hu : ∀ n z, ‖deriv (incr D j n) z‖ ≤ 4 * D.δ₀ / 2 / 2 ^ n := by
    intro n z
    rw [Real.norm_eq_abs]
    rcases n with _ | n
    · rw [hd]
      have h1 := (adm_stage hD 1 j).2.2.2 z
      have h0 := (adm_stage hD 0 j).2.2.2 z
      have := abs_sub (deriv ((stage D (0 + 1)).b j) z) (deriv ((stage D 0).b j) z)
      norm_num
      linarith
    · rw [← iteratedDeriv_one]
      refine (abs_iteratedDeriv_incr_le hD j (by omega) z).trans ((tau_le_geom hD _).trans ?_)
      gcongr
      linarith
  have hsum : Summable fun n => deriv ((stage D (n + 1)).b j) y - deriv ((stage D n).b j) y :=
    Summable.of_norm_bounded (hasSum_geometric_two' _).summable fun n => (hd n y) ▸ hu n y
  rw [show lim D j = fun z => ∑' n, incr D j n z from rfl,
    deriv_tsum_apply (g := incr D j) (hasSum_geometric_two' _).summable
      (fun n => (hdiff (n + 1)).sub (hdiff n)) hu (summable_incr hD j 0) y, tsum_congr fun n => hd n y]
  refine abs_tsum_telescope_le (g := fun n => deriv ((stage D n).b j) y) hsum ?_
    fun n => (adm_stage hD n j).2.2.2 y
  show deriv (fun _ => (0 : ℝ)) y = 0
  simp

theorem incr_eq_zero_of_notMem_Ioo (hD : D.Good) (j : Fin m) (n : ℕ) {y : ℝ}
    (hy : y ∉ Ioo (0 : ℝ) 1) : incr D j n y = 0 := by
  rw [incr, (adm_stage hD (n + 1) j).2.1 y hy, (adm_stage hD n j).2.1 y hy, sub_self]

/-- The limiting perturbation is admissible with size `δ₀`. -/
theorem adm_lim (hD : D.Good) : Adm D.δ₀ (lim D) := fun j =>
  ⟨contDiff_lim hD j, fun y hy => by simp [lim, incr_eq_zero_of_notMem_Ioo hD j _ hy],
    abs_lim_le hD j, abs_deriv_lim_le hD j⟩

/-- The limiting perturbation vanishes outside the union of the supports. -/
theorem lim_eq_zero (hD : D.Good) (j : Fin m) {y : ℝ} (hy : y ∉ ⋃ n, (stage D (n + 1)).U) :
    lim D j y = 0 := by
  have h : ∀ n, incr D j n y = 0 := fun n => by
    rw [incr, (next_stage hD n).2.2.2.1 j y fun h => hy (mem_iUnion.2 ⟨n, h⟩), sub_self]
  simp [lim, h]

/-- The limit keeps the separation and the non-return conditions of stage `n`. -/
theorem stab_lim (hD : D.Good) (n : ℕ) :
    wordMap (ext D.f D.v (lim D)) (D.e n).1.1 (stage D (n + 1)).x ≠
        wordMap (ext D.f D.v (lim D)) (D.e n).1.2 (stage D (n + 1)).x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < 2 ^ (n + 1) * D.L →
        Disjoint (wordMap (ext D.f D.v (lim D)) h '' (stage D (n + 1)).U)
          (stage D (n + 1)).U :=
  (next_stage hD n).2.2.2.2.2.2 (lim D) (adm_mono (adm_lim hD) hD.le)
    fun j y => abs_lim_sub_le hD j n y

/-- Every pair of distinct words is separated by the limit at a point of `K'`. -/
theorem sep_lim (hD : D.Good) (he : Function.Surjective D.e) {u w : List (ι ⊕ Fin m)}
    (huw : u ≠ w) : ∃ x ∈ D.K', wordMap (ext D.f D.v (lim D)) u x ≠
      wordMap (ext D.f D.v (lim D)) w x := by
  obtain ⟨n, hn⟩ := he ⟨(u, w), huw⟩
  have h := (stab_lim hD n).1
  rw [hn] at h
  exact ⟨_, (next_stage hD n).2.2.2.2.2.1, h⟩

/-- The limit of the construction for data with a surjective enumeration. -/
theorem exists_limit_of_good (hD : D.Good) (he : Function.Surjective D.e) :
    ∃ (b : Fin m → ℝ → ℝ) (U : ℕ → Set ℝ), Adm D.δ₀ b ∧ (∀ j x, x ∉ ⋃ n, U n → b j x = 0) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) ∧
      (∀ n (h : List (ι ⊕ Fin m)), h ≠ [] → h.length < 2 ^ (n + 1) * D.L →
        Disjoint (wordMap (ext D.f D.v b) h '' U n) (U n)) ∧
      ∀ u w : List (ι ⊕ Fin m), u ≠ w →
        ∃ x ∈ D.K', wordMap (ext D.f D.v b) u x ≠ wordMap (ext D.f D.v b) w x :=
  ⟨lim D, fun n => (stage D (n + 1)).U, adm_lim hD, fun j _ hx => lim_eq_zero hD j hx,
    fun n x hx y hy => ((next_stage hD n).2.2.2.2.1 x hx y hy).trans (min_le_right _ _),
    fun n h hh hlen => (stab_lim hD n).2 h hh hlen, fun _ _ huw => sep_lim hD he huw⟩

end BumpLimit

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ → ℝ} {K' : Set ℝ}

/-- Iterating the step over all pairs of distinct words gives limiting perturbations and
supports `U_n` with the properties of Section 3.1: the perturbations vanish outside the
supports, `diam U_n ≤ exp (-(n+1)²)`, the short returns (3.2) are excluded, and every pair
of distinct words is separated at a point of `K'`. -/
theorem exists_limit {v : List ι} {m : ℕ} {δs : ℝ} (hstep : StepProperty f v m K' δs)
    (hstab : StabProperty f v m δs) (hK' : K' ⊆ I) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀s : δ₀ ≤ δs)
    (L : ℕ) :
    ∃ (b : Fin m → ℝ → ℝ) (U : ℕ → Set ℝ), Adm δ₀ b ∧ (∀ j x, x ∉ ⋃ n, U n → b j x = 0) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) ∧
      (∀ n (h : List (ι ⊕ Fin m)), h ≠ [] → h.length < 2 ^ (n + 1) * L →
        Disjoint (wordMap (ext f v b) h '' U n) (U n)) ∧
      ∀ u w : List (ι ⊕ Fin m), u ≠ w →
        ∃ x ∈ K', wordMap (ext f v b) u x ≠ wordMap (ext f v b) w x := by
  have : Nonempty (BumpLimit.Pair ι m) :=
    ⟨⟨([], [Sum.inl (Classical.arbitrary ι)]), by simp⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (BumpLimit.Pair ι m)
  exact BumpLimit.exists_limit_of_good (D := ⟨f, v, K', δs, δ₀, L, e⟩)
    ⟨hstep, hstab, hK', hδ₀, hδ₀s⟩ he

end SmoothDimensionDrop.Bumps
