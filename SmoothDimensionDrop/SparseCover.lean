module

public import SmoothDimensionDrop.SparseCoverSets
public import SmoothDimensionDrop.SparseCoverSum

@[expose] public section

/-! Lemma 3.1: the covering argument bounding the Hausdorff dimension of the attractor
when the copies of `f_v` differ from `f_v` only on sets with long return times. -/

namespace SmoothDimensionDrop.SparseCover

open MeasureTheory IntervalGeometry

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
  set B : ℕ := Fintype.card (Fin ℓ → ι ⊕ Fin m)
  set k : ℕ := (4 * B) ^ 2 + 2
  refine ⟨ℓ * k, le_trans (by omega) (Nat.le_mul_of_pos_left k hℓ), ?_⟩
  intro g U K hg hK hgv hU hret
  have hF : ∀ a, C1Branch (Sum.elim f g a) :=
    Sum.forall.2 ⟨fun i => (hf i).c1Branch, fun j => (hg j).c1Branch⟩
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast Fintype.card_pos
  set lam : ℝ := 4 * B with hlam_def
  have hlam : 1 ≤ lam := by linarith
  set S := ∑ u : Fin ℓ → ι ⊕ Fin m, intervalLip (wordMap (Sum.elim f g) (List.ofFn u)) ^ q *
    lam⁻¹ ^ (List.ofFn u).countP (fun a => a.isRight)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ =>
    mul_nonneg (Real.rpow_nonneg (intervalLip_nonneg _) _)
      (pow_nonneg (inv_nonneg.2 (by linarith)) _)
  have hS : S ≤ 1 / 2 := by
    have h4 : lam⁻¹ * B = 1 / 4 := by rw [hlam_def]; field_simp
    linarith [block_sum_le hF hq (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hlam) ℓ]
  have hρ1 : lam ^ 2 / 2 ^ k < 1 := by
    rw [hlam_def, div_lt_one (by positivity)]
    exact_mod_cast (lt_trans (by omega) Nat.lt_two_pow_self : (4 * B) ^ 2 < 2 ^ k)
  have hC : (1 - ENNReal.ofReal (Real.exp (-q)))⁻¹ ≠ ⊤ := by simp [tsub_eq_zero_iff_le, hq]
  refine Covers.hausdorffMeasure_eq_zero_of_covers hq
    (fun n => Sum.elim (smallSet (Sum.elim f g) U (ℓ := ℓ) (M := n * k) n)
      (sparseSet (Sum.elim f g) (ℓ := ℓ) (M := n * k) n))
    (fun n => subset_cover (by positivity) hK hgv hv hret (by ring))
    (c := fun n => ENNReal.ofReal ((2 ^ (k * ℓ) * B ^ k : ℝ) ^ n * Real.exp (-q * n ^ 2)) *
      (1 - ENNReal.ofReal (Real.exp (-q)))⁻¹ + ENNReal.ofReal ((lam ^ 2 / 2 ^ k) ^ n)) ?_
    fun n => ?_
  · simpa using (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (tendsto_pow_mul_exp_neg_sq (by positivity) hq)) (Or.inr hC)).add
      (ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1))
  · rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    refine add_le_add ((smallSet_tsum_le hF hU hq ℓ (n * k) n).trans ?_)
      ((sparseSet_tsum_le hF hq hlam ℓ (n * k) n).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      gcongr
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast (Nat.mul_le_mul_right _ Nat.lt_two_pow_self).trans_eq (by ring)
    · calc lam ^ (2 * n) * S ^ (n * k) ≤ lam ^ (2 * n) * (1 / 2) ^ (n * k) := by gcongr
        _ = (lam ^ 2 / 2 ^ k) ^ n := by
          rw [one_div_pow, mul_one_div, div_pow, ← pow_mul, ← pow_mul, mul_comm k n]

end SmoothDimensionDrop.SparseCover
