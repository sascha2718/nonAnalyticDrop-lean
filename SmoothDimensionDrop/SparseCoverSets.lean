module

public import SmoothDimensionDrop.SparseCoverCount
public import SmoothDimensionDrop.SparseCoverWords

@[expose] public section

/-! The cover in the proof of Lemma 3.1 and the costs of its two parts. -/

namespace SmoothDimensionDrop.SparseCover

open Set IntervalGeometry
open scoped ENNReal

variable {ι κ σ : Type*}

/-- The images of the sets `U j`, `j ≥ n`, under the prefixes of words of `M` blocks of
length `ℓ`. The index `p = (j, k, b)` gives the image of `U j ∩ I` under the first `k`
letters of the word of `b`. -/
def smallSet (F : σ → ℝ → ℝ) (U : ℕ → Set ℝ) {ℓ M : ℕ} (n : ℕ)
    (p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ)) : Set ℝ :=
  if n ≤ p.1 then wordMap F ((blockWord p.2.2).take p.2.1) '' (U p.1 ∩ I) else ∅

/-- The cylinders of the words of `M` blocks of length `ℓ` with at most `2 n` letters
`inr`. -/
def sparseSet (F : ι ⊕ κ → ℝ → ℝ) {ℓ M : ℕ} (n : ℕ) (b : Fin M → Fin ℓ → ι ⊕ κ) : Set ℝ :=
  if (blockWord b).countP (fun a => a.isRight) ≤ 2 * n then wordMap F (blockWord b) '' I else ∅

/-- The two families cover the attractor. A point either has an orbit
point in some `U j` with `j ≥ n` within the first `n L` steps, or its coding has at most
`2 n` letters `inr`. -/
theorem subset_cover {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {U : ℕ → Set ℝ} {K : Set ℝ} {v : List ι}
    {L ℓ M n : ℕ} (hL : 0 < L) (hK : IsAttractor (Sum.elim f g) K)
    (hgv : ∀ j, ∀ x ∈ I, x ∉ ⋃ n, U n → g j x = wordMap f v x) (hv : v ≠ [])
    (hret : ∀ j (h : List (ι ⊕ κ)), h ≠ [] → h.length < 2 ^ (j + 1) * L →
      Disjoint (wordMap (Sum.elim f g) h '' U j) (U j))
    (hML : M * ℓ = n * L) :
    K ⊆ ⋃ i, Sum.elim (smallSet (Sum.elim f g) U (ℓ := ℓ) (M := M) n)
      (sparseSet (Sum.elim f g) (ℓ := ℓ) (M := M) n) i := by
  intro x hx
  obtain ⟨w, hw, y, hy, rfl, hadm⟩ := exists_coding hK hgv hv (M * ℓ) hx
  obtain ⟨b, rfl⟩ : ∃ b : Fin M → Fin ℓ → ι ⊕ κ, blockWord b = w :=
    ⟨_, (List.ofFn_mul fun k : Fin (M * ℓ) => w[(k : ℕ)]).symm.trans
      (List.ext_getElem (by simp [hw]) (by simp))⟩
  by_cases hA : ∃ k ≤ (blockWord b).length, ∃ j, n ≤ j ∧
      wordMap (Sum.elim f g) ((blockWord b).drop k) y ∈ U j
  · obtain ⟨k, hk, j, hj, hkU⟩ := hA
    refine mem_iUnion.2 ⟨Sum.inl (j, ⟨k, Nat.lt_succ_of_le (hw ▸ hk)⟩, b), ?_⟩
    simp only [Sum.elim_inl, smallSet, hj, ↓reduceIte]
    refine ⟨_, ⟨hkU, hK.subset_I (hK.wordMap_mem _ hy)⟩, ?_⟩
    conv_rhs => rw [← List.take_append_drop k (blockWord b), wordMap_append]
    rfl
  · push Not at hA
    refine mem_iUnion.2 ⟨Sum.inr b, ?_⟩
    simp only [Sum.elim_inr, sparseSet, countP_isRight_le hL hret (hw.trans hML) hadm hA,
      ↓reduceIte]
    exact ⟨y, hK.subset_I hy, rfl⟩

/-- The cost of the first family. A set with index `(j, k, b)`, `j ≥ n`, has diameter at
most `e^{-(j+1)²}`, and `(j + 1)² ≥ n² + j`. -/
theorem smallSet_tsum_le [Fintype σ] {F : σ → ℝ → ℝ} (hF : ∀ a, C1Branch (F a))
    {U : ℕ → Set ℝ}
    (hU : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) {q : ℝ}
    (hq : 0 < q) (ℓ M n : ℕ) :
    ∑' p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ), Metric.ediam (smallSet F U n p) ^ q ≤
      (Fintype.card (Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ)) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-q * n ^ 2)) * (1 - ENNReal.ofReal (Real.exp (-q)))⁻¹ := by
  calc _ ≤ ∑' p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ),
        ENNReal.ofReal (Real.exp (-q * n ^ 2)) * ENNReal.ofReal (Real.exp (-q)) ^ p.1 := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        unfold smallSet
        split_ifs with hn
        · have hd : Metric.ediam (wordMap F ((blockWord p.2.2).take p.2.1) '' (U p.1 ∩ I)) ≤
              ENNReal.ofReal (Real.exp (-((p.1 : ℝ) + 1) ^ 2)) := by
            refine Metric.ediam_le_of_forall_dist_le ?_
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
            exact ((lip_bound (contDiffOn_wordMap (fun a => (hF a).1) _) hx.2 hy.2).trans
              (mul_le_of_le_one_left (abs_nonneg _) (intervalLip_le_one hF _))).trans
              (hU _ x hx.1 y hy.1)
          have hnj : (n : ℝ) ^ 2 + p.1 ≤ ((p.1 : ℝ) + 1) ^ 2 := by
            nlinarith [(by exact_mod_cast hn : (n : ℝ) ≤ p.1)]
          refine (ENNReal.rpow_le_rpow hd hq.le).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
            ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_nat_mul, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hnj hq.le]))
        · simp [hq]
    _ = _ := by
        rw [ENNReal.tsum_prod']
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc]

/-- Rankin's bound for the cost of the second family: for `λ ≥ 1` it is at most `λ^{2n}`
times the `M`-th power of the block sum weighted by `λ^{-#inr}`. A cylinder has diameter at
most the Lipschitz constant of its map, which is submultiplicative over the blocks. -/
theorem sparseSet_tsum_le [Fintype ι] [Fintype κ] {F : ι ⊕ κ → ℝ → ℝ}
    (hF : ∀ a, C1Branch (F a)) {q lam : ℝ} (hq : 0 < q) (hlam : 1 ≤ lam) (ℓ M n : ℕ) :
    ∑' b : Fin M → Fin ℓ → ι ⊕ κ, Metric.ediam (sparseSet F n b) ^ q ≤
      ENNReal.ofReal (lam ^ (2 * n) * (∑ u : Fin ℓ → ι ⊕ κ,
        intervalLip (wordMap F (List.ofFn u)) ^ q *
          lam⁻¹ ^ (List.ofFn u).countP (fun a => a.isRight)) ^ M) := by
  rw [← Fin.prod_const M, Fintype.prod_sum, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (by positivity) (Finset.prod_nonneg
      fun i _ => mul_nonneg (Real.rpow_nonneg (intervalLip_nonneg _) _) (by positivity)),
    tsum_fintype]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold sparseSet
  split_ifs with hc
  · have hdiam : Metric.ediam (wordMap F (blockWord b) '' I) ≤
        ENNReal.ofReal (intervalLip (wordMap F (blockWord b))) := by
      refine Metric.ediam_le_of_forall_dist_le ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (lip_bound (contDiffOn_wordMap (fun a => (hF a).1) _) hx hy).trans
        (mul_le_of_le_one_right (intervalLip_nonneg _) (Real.dist_le_of_mem_Icc_01 hx hy))
    refine (ENNReal.rpow_le_rpow hdiam hq.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (intervalLip_nonneg _) hq.le]
    apply ENNReal.ofReal_le_ofReal
    rw [blockWord, List.countP_flatten, List.map_ofFn, List.sum_ofFn] at hc
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Real.finsetProd_rpow _ _ (fun i _ => intervalLip_nonneg _), mul_left_comm]
    refine (Real.rpow_le_rpow (intervalLip_nonneg _) (wordLip_blockWord_le hF b) hq.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg
        (Finset.prod_nonneg fun i _ => intervalLip_nonneg _) _) ?_)
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ hlam hc
  · simp [hq]

end SmoothDimensionDrop.SparseCover
