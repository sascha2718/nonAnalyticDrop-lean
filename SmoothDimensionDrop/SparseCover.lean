module

public import SmoothDimensionDrop.PressureFunction
public import SmoothDimensionDrop.SparseCoverSets

@[expose] public section

/-! Lemma 3.1: the covering argument bounding the Hausdorff dimension of the attractor
when the copies of `f_v` differ from `f_v` only on sets with long return times. -/

namespace SmoothDimensionDrop.SparseCover

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- The cost of the first family tends to zero: `(n k ℓ + 1) B^{n k} e^{-q n²} → 0`. -/
theorem tendsto_card_mul_exp {B k ℓ : ℕ} {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (((n * k * ℓ + 1) * B ^ (n * k) : ℕ) : ℝ) * Real.exp (-q * n ^ 2))
      atTop (𝓝 0) := by
  have hD := tendsto_pow_mul_exp_neg_sq (D := ((2 ^ (k * ℓ) * B ^ k : ℕ) : ℝ))
    (Nat.cast_nonneg _) hq
  have hle (n : ℕ) : (n * k * ℓ + 1) * B ^ (n * k) ≤ (2 ^ (k * ℓ) * B ^ k) ^ n := by
    calc (n * k * ℓ + 1) * B ^ (n * k) ≤ 2 ^ (n * k * ℓ) * B ^ (n * k) :=
          Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = (2 ^ (k * ℓ) * B ^ k) ^ n := by ring
  refine squeeze_zero (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hD
  rw [← Nat.cast_pow]
  exact_mod_cast hle n

/-- Lemma 3.1. Suppose that some partition sum of the original system at the exponent `q`
is below `1/4`. There is an integer `L ≥ 2`, depending only on the original system, the
number `m` of copies and `q`, such that `H^q(K) = 0` for every system extended by regular
branches `g_j` that coincide with `f_v` outside sets `U_n` with `diam U_n ≤ exp (-(n+1)²)`
and with no returns `f_h(U_n) ∩ U_n ≠ ∅` for `1 ≤ |h| < 2^(n+1) L`. -/
theorem hausdorffMeasure_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, RegularBranch α (f i)) {q : ℝ} (hq : 0 < q) {ℓ : ℕ}
    (hℓ : 0 < ℓ)
    (hsum : ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q < 1 / 4)
    (v : List ι) (hv : v ≠ []) (m : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (g : Fin m → ℝ → ℝ) (U : ℕ → Set ℝ) (K : Set ℝ),
      (∀ j, RegularBranch α (g j)) → IsAttractor (Sum.elim f g) K →
      (∀ j, ∀ x ∈ I, x ∉ ⋃ n, U n → g j x = wordMap f v x) →
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) →
      (∀ n (h : List (ι ⊕ Fin m)), h ≠ [] → h.length < 2 ^ (n + 1) * L →
        Disjoint (wordMap (Sum.elim f g) h '' U n) (U n)) →
      Measure.hausdorffMeasure q K = 0 := by
  classical
  set B : ℕ := Fintype.card (Fin ℓ → ι ⊕ Fin m) with hB
  set k : ℕ := (4 * B) ^ 2 + 2 with hk
  have hkB : (4 * B) ^ 2 < 2 ^ k := lt_trans (by omega) Nat.lt_two_pow_self
  refine ⟨ℓ * k, le_trans (by omega) (Nat.le_mul_of_pos_left k hℓ), ?_⟩
  intro g U K hg hK hgv hU hret
  have hF : ∀ a, RegularBranch α (Sum.elim f g a) := fun a => by
    cases a with
    | inl i => exact hf i
    | inr j => exact hg j
  have hL : 0 < ℓ * k := by positivity
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast Fintype.card_pos
  set lam : ℝ := 4 * B with hlam_def
  have hlam : 1 ≤ lam := by linarith
  set S := ∑ u : Fin ℓ → ι ⊕ Fin m, intervalLip (wordMap (Sum.elim f g) (List.ofFn u)) ^ q *
    lam⁻¹ ^ (List.ofFn u).countP (fun a => a.isRight) with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ =>
    mul_nonneg (Real.rpow_nonneg (intervalLip_nonneg _) _)
      (pow_nonneg (inv_nonneg.2 (by linarith)) _)
  have hS : S ≤ 1 / 2 := by
    refine (block_sum_le hF hq (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hlam) ℓ).trans
      ?_
    have h4 : lam⁻¹ * (B : ℝ) = 1 / 4 := by
      rw [hlam_def]
      field_simp
    rw [← hB, h4]
    linarith
  set ρ : ℝ := (4 * B : ℝ) ^ 2 * (1 / 2) ^ k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h : ((4 * B : ℕ) : ℝ) ^ 2 < (2 : ℝ) ^ k := by exact_mod_cast hkB
    push_cast at h
    rw [hρ, one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact h
  have hsparse (n : ℕ) : ∑ b : Fin (n * k) → Fin ℓ → ι ⊕ Fin m,
      (if (blockWord b).countP (fun a => a.isRight) ≤ 2 * n then
        intervalLip (wordMap (Sum.elim f g) (blockWord b)) ^ q else 0) ≤ ρ ^ n := by
    refine (sparse_sum_le hF hq hlam ℓ (n * k) (2 * n)).trans ?_
    calc lam ^ (2 * n) * S ^ (n * k) ≤ lam ^ (2 * n) * (1 / 2) ^ (n * k) := by gcongr
      _ = ρ ^ n := by
          rw [hρ, hlam_def, mul_pow ((4 * (B : ℝ)) ^ 2), ← pow_mul, ← pow_mul, Nat.mul_comm k n]
  set C : ℝ≥0∞ := (1 - ENNReal.ofReal (Real.exp (-q)))⁻¹ with hC
  have hCtop : C ≠ ⊤ := by
    rw [hC, Ne, ENNReal.inv_eq_top]
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hq)))).ne'
  refine hausdorffMeasure_eq_zero_of_covers hq
    (fun n => smallSet (Sum.elim f g) U (ℓ := ℓ) (M := n * k) n)
    (fun n => sparseSet (Sum.elim f g) (ℓ := ℓ) (M := n * k) n)
    (fun n => subset_cover hL hK hgv hv hret (by ring))
    (c := fun n => ENNReal.ofReal ((((n * k * ℓ + 1) * B ^ (n * k) : ℕ) : ℝ) *
      Real.exp (-q * n ^ 2)) * C + ENNReal.ofReal (ρ ^ n)) ?_ ?_
  · have h1 := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (tendsto_card_mul_exp (B := B) (k := k) (ℓ := ℓ) hq)) (Or.inr hCtop)
    have h2 := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    simpa using h1.add h2
  · intro n
    refine add_le_add ((smallSet_tsum_le hF hU hq ℓ (n * k) n).trans (le_of_eq ?_))
      ((sparseSet_tsum_le hF hq ℓ (n * k) n).trans (ENNReal.ofReal_le_ofReal (hsparse n)))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    congr 3
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]

end SmoothDimensionDrop.SparseCover
