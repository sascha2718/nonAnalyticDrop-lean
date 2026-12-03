module

public import SmoothDimensionDrop.SparseCoverCount
public import SmoothDimensionDrop.SparseCoverSum

@[expose] public section

/-! The cover in the proof of Lemma 3.1 and the costs of its two parts. -/

namespace SmoothDimensionDrop.SparseCover

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι κ σ : Type*} {α : ℝ}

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
    K ⊆ (⋃ p, smallSet (Sum.elim f g) U (ℓ := ℓ) (M := M) n p) ∪
      ⋃ b, sparseSet (Sum.elim f g) (ℓ := ℓ) (M := M) n b := by
  intro x hx
  obtain ⟨w, hw, y, hy, rfl, hadm⟩ := exists_coding hK hgv hv (M * ℓ) hx
  obtain ⟨b, rfl⟩ := exists_blockWord_eq M w hw
  by_cases hA : ∃ k ≤ (blockWord b).length, ∃ j, n ≤ j ∧
      wordMap (Sum.elim f g) ((blockWord b).drop k) y ∈ U j
  · obtain ⟨k, hk, j, hj, hkU⟩ := hA
    rw [length_blockWord] at hk
    refine Or.inl (mem_iUnion.2 ⟨(j, ⟨k, Nat.lt_succ_of_le hk⟩, b), ?_⟩)
    simp only [smallSet, hj, ↓reduceIte]
    refine ⟨_, ⟨hkU, hK.subset_I (hK.wordMap_mem _ hy)⟩, ?_⟩
    conv_rhs => rw [← List.take_append_drop k (blockWord b), wordMap_append]
    rfl
  · push Not at hA
    refine Or.inr (mem_iUnion.2 ⟨b, ?_⟩)
    have hc : (blockWord b).countP (fun a => a.isRight) ≤ 2 * n :=
      countP_isRight_le hL hret (by rw [length_blockWord, hML]) hadm
        (fun k hk j hj => by
          by_contra h
          exact hA k hk j (not_lt.1 h) hj)
    simp only [sparseSet, hc, ↓reduceIte]
    exact ⟨y, hK.subset_I hy, rfl⟩

/-- Each set of the first family has `q`-th power of diameter at most `e^{-q n²} e^{-q j}`. -/
theorem smallSet_ediam_rpow_le {F : σ → ℝ → ℝ} (hF : ∀ a, RegularBranch α (F a))
    {U : ℕ → Set ℝ}
    (hU : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) {q : ℝ}
    (hq : 0 < q) {ℓ M : ℕ} (n : ℕ) (p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ)) :
    Metric.ediam (smallSet F U n p) ^ q ≤
      ENNReal.ofReal (Real.exp (-q * n ^ 2)) * ENNReal.ofReal (Real.exp (-q)) ^ p.1 := by
  unfold smallSet
  split_ifs with hn
  · have hd : Metric.ediam (wordMap F ((blockWord p.2.2).take p.2.1) '' (U p.1 ∩ I)) ≤
        ENNReal.ofReal (Real.exp (-((p.1 : ℝ) + 1) ^ 2)) := by
      apply Metric.ediam_le
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        ((abs_wordMap_sub_le hF _ hx.2 hy.2).trans (hU _ x hx.1 y hy.1))
    have hnj : (n : ℝ) ≤ p.1 := by exact_mod_cast hn
    have h2 : (n : ℝ) ^ 2 + p.1 ≤ ((p.1 : ℝ) + 1) ^ 2 := by nlinarith
    calc _ ≤ ENNReal.ofReal (Real.exp (-((p.1 : ℝ) + 1) ^ 2)) ^ q :=
          ENNReal.rpow_le_rpow hd hq.le
      _ = ENNReal.ofReal (Real.exp (-((p.1 : ℝ) + 1) ^ 2 * q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, Real.exp_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-q * n ^ 2) * Real.exp (-q) ^ p.1) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.2
          nlinarith [mul_le_mul_of_nonneg_left h2 hq.le]
      _ = _ := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le]
  · rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hq]
    exact zero_le

/-- The cost of the first family. -/
theorem smallSet_tsum_le [Fintype σ] {F : σ → ℝ → ℝ} (hF : ∀ a, RegularBranch α (F a))
    {U : ℕ → Set ℝ}
    (hU : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ Real.exp (-((n : ℝ) + 1) ^ 2)) {q : ℝ}
    (hq : 0 < q) (ℓ M n : ℕ) :
    ∑' p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ), Metric.ediam (smallSet F U n p) ^ q ≤
      (Fintype.card (Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ)) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-q * n ^ 2)) * (1 - ENNReal.ofReal (Real.exp (-q)))⁻¹ := by
  calc _ ≤ ∑' p : ℕ × Fin (M * ℓ + 1) × (Fin M → Fin ℓ → σ),
        ENNReal.ofReal (Real.exp (-q * n ^ 2)) * ENNReal.ofReal (Real.exp (-q)) ^ p.1 :=
        ENNReal.tsum_le_tsum fun p => smallSet_ediam_rpow_le hF hU hq n p
    _ = _ := by
        rw [ENNReal.tsum_prod']
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc]

/-- The cylinder of a word has diameter at most the Lipschitz constant of its map. -/
theorem ediam_image_I_le {F : σ → ℝ → ℝ} (hF : ∀ a, RegularBranch α (F a)) (w : List σ) :
    Metric.ediam (wordMap F w '' I) ≤ ENNReal.ofReal (intervalLip (wordMap F w)) := by
  apply Metric.ediam_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hxy : |x - y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  calc _ ≤ intervalLip (wordMap F w) * |x - y| :=
        IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hF w) hx hy
    _ ≤ intervalLip (wordMap F w) * 1 := mul_le_mul_of_nonneg_left hxy (intervalLip_nonneg _)
    _ = _ := mul_one _

/-- The cost of the second family. -/
theorem sparseSet_tsum_le [Fintype ι] [Fintype κ] {F : ι ⊕ κ → ℝ → ℝ}
    (hF : ∀ a, RegularBranch α (F a)) {q : ℝ} (hq : 0 < q) (ℓ M n : ℕ) :
    ∑' b : Fin M → Fin ℓ → ι ⊕ κ, Metric.ediam (sparseSet F n b) ^ q ≤
      ENNReal.ofReal (∑ b : Fin M → Fin ℓ → ι ⊕ κ,
        (if (blockWord b).countP (fun a => a.isRight) ≤ 2 * n then
          intervalLip (wordMap F (blockWord b)) ^ q else 0)) := by
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun b _ => by
    split_ifs
    · exact Real.rpow_nonneg (intervalLip_nonneg _) _
    · exact le_rfl)]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold sparseSet
  split_ifs
  · rw [← ENNReal.ofReal_rpow_of_nonneg (intervalLip_nonneg _) hq.le]
    exact ENNReal.rpow_le_rpow (ediam_image_I_le hF _) hq.le
  · rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hq]
    exact zero_le

end SmoothDimensionDrop.SparseCover
