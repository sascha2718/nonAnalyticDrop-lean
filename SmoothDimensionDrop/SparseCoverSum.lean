module

public import SmoothDimensionDrop.SparseCoverWords

@[expose] public section

/-! Estimates for Lemma 3.1: the weighted sum over words with few letters `inr`, a
superexponential decay, and a criterion for zero Hausdorff measure by countable covers. -/

namespace SmoothDimensionDrop.SparseCover

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι κ : Type*} {α : ℝ}

/-- The weighted sum over blocks of length `ℓ`. Blocks without letters `inr` contribute the
partition sum of the original system, every other block contributes at most `θ`. -/
theorem block_sum_le [Fintype ι] [Nonempty ι] [Fintype κ] {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ}
    (hF : ∀ a, RegularBranch α (Sum.elim f g a)) {q θ : ℝ} (hq : 0 < q) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (ℓ : ℕ) :
    ∑ u : Fin ℓ → ι ⊕ κ, intervalLip (wordMap (Sum.elim f g) (List.ofFn u)) ^ q *
        θ ^ (List.ofFn u).countP (fun a => a.isRight) ≤
      ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q +
        θ * Fintype.card (Fin ℓ → ι ⊕ κ) := by
  classical
  set c : (Fin ℓ → ι ⊕ κ) → ℝ := fun u =>
    intervalLip (wordMap (Sum.elim f g) (List.ofFn u)) ^ q *
      θ ^ (List.ofFn u).countP (fun a => a.isRight)
  set G : Finset (Fin ℓ → ι ⊕ κ) := Finset.univ.image fun u₀ : Fin ℓ → ι => Sum.inl ∘ u₀
  have hinj : Function.Injective fun u₀ : Fin ℓ → ι => (Sum.inl ∘ u₀ : Fin ℓ → ι ⊕ κ) :=
    Sum.inl_injective.comp_left
  have hG : ∑ u ∈ G, c u = ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q := by
    rw [Finset.sum_image fun x _ y _ h => hinj h]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    simp only [c, ← List.map_ofFn, wordMap_map_inl, List.countP_map]
    simp [Function.comp_def]
  have hGc : ∀ u ∈ Gᶜ, c u ≤ θ := by
    intro u hu
    have hr : ∃ i, (u i).isRight = true := by
      by_contra hcon
      push Not at hcon
      apply Finset.mem_compl.1 hu
      refine Finset.mem_image.2
        ⟨fun i => Sum.elim id (fun _ => Classical.arbitrary ι) (u i), Finset.mem_univ _, ?_⟩
      funext i
      have := hcon i
      cases h : u i with
      | inl x => simp [h]
      | inr y => simp [h] at this
    obtain ⟨i, hi⟩ := hr
    have hpos : (List.ofFn u).countP (fun a => a.isRight) ≠ 0 :=
      (List.countP_pos_iff.2 ⟨u i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩).ne'
    calc c u ≤ 1 * θ :=
          mul_le_mul (Real.rpow_le_one (intervalLip_nonneg _) (wordLip_le_one hF _) hq.le)
            (pow_le_of_le_one hθ hθ1 hpos) (by positivity) zero_le_one
      _ = θ := one_mul θ
  rw [← Finset.sum_add_sum_compl G c, hG]
  gcongr
  calc ∑ u ∈ Gᶜ, c u ≤ ∑ _u ∈ Gᶜ, θ := Finset.sum_le_sum hGc
    _ ≤ ∑ _u : Fin ℓ → ι ⊕ κ, θ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hθ)
    _ = θ * Fintype.card (Fin ℓ → ι ⊕ κ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Rankin's bound for words of `M` blocks with at most `n` letters `inr`: for `λ ≥ 1`, the
sum of their weights is at most `λ^n` times the `M`-th power of the block sum weighted by
`λ^{-#inr}`. -/
theorem sparse_sum_le [Fintype ι] [Fintype κ] {F : ι ⊕ κ → ℝ → ℝ}
    (hF : ∀ a, RegularBranch α (F a)) {q lam : ℝ} (hq : 0 < q) (hlam : 1 ≤ lam) (ℓ M n : ℕ) :
    ∑ b : Fin M → Fin ℓ → ι ⊕ κ,
        (if (blockWord b).countP (fun a => a.isRight) ≤ n then
          intervalLip (wordMap F (blockWord b)) ^ q else 0) ≤
      lam ^ n * (∑ u : Fin ℓ → ι ⊕ κ, intervalLip (wordMap F (List.ofFn u)) ^ q *
        lam⁻¹ ^ (List.ofFn u).countP (fun a => a.isRight)) ^ M := by
  classical
  set d : (Fin ℓ → ι ⊕ κ) → ℝ := fun u => intervalLip (wordMap F (List.ofFn u)) ^ q *
    lam⁻¹ ^ (List.ofFn u).countP (fun a => a.isRight)
  have hθ0 : 0 ≤ lam⁻¹ := inv_nonneg.2 (zero_le_one.trans hlam)
  have hθ1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hd (u : Fin ℓ → ι ⊕ κ) : 0 ≤ d u :=
    mul_nonneg (Real.rpow_nonneg (intervalLip_nonneg _) _) (pow_nonneg hθ0 _)
  have hterm (b : Fin M → Fin ℓ → ι ⊕ κ) :
      (if (blockWord b).countP (fun a => a.isRight) ≤ n then
        intervalLip (wordMap F (blockWord b)) ^ q else 0) ≤ lam ^ n * ∏ i, d (b i) := by
    have hprod : 0 ≤ ∏ i, d (b i) := Finset.prod_nonneg fun i _ => hd (b i)
    split_ifs with hc
    · have h1 : intervalLip (wordMap F (blockWord b)) ^ q ≤
          ∏ i, intervalLip (wordMap F (List.ofFn (b i))) ^ q := by
        rw [Real.finsetProd_rpow _ _ (fun i _ => intervalLip_nonneg _)]
        exact Real.rpow_le_rpow (intervalLip_nonneg _) (wordLip_blockWord_le hF b) hq.le
      have h2 : 1 ≤ lam ^ n * ∏ i, lam⁻¹ ^ (List.ofFn (b i)).countP (fun a => a.isRight) := by
        rw [Finset.prod_pow_eq_pow_sum, ← countP_blockWord]
        calc (1 : ℝ) = lam ^ n * lam⁻¹ ^ n := by
              rw [inv_pow, mul_inv_cancel₀ (pow_pos (by linarith) n).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1 hc) (by positivity)
      calc _ ≤ (∏ i, intervalLip (wordMap F (List.ofFn (b i))) ^ q) *
            (lam ^ n * ∏ i, lam⁻¹ ^ (List.ofFn (b i)).countP (fun a => a.isRight)) :=
            h1.trans (le_mul_of_one_le_right
              (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (intervalLip_nonneg _) _) h2)
        _ = lam ^ n * ∏ i, d (b i) := by
            simp only [d, Finset.prod_mul_distrib]
            ring
    · exact mul_nonneg (by positivity) hprod
  have hprod := Fintype.prod_sum (fun (_ : Fin M) (u : Fin ℓ → ι ⊕ κ) => d u)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc _ ≤ ∑ b : Fin M → Fin ℓ → ι ⊕ κ, lam ^ n * ∏ i, d (b i) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = lam ^ n * (∑ u, d u) ^ M := by rw [← Finset.mul_sum, hprod]

/-- `D^n e^{-q n²} → 0`. -/
theorem tendsto_pow_mul_exp_neg_sq {D q : ℝ} (hD : 0 ≤ D) (hq : 0 < q) :
    Tendsto (fun n : ℕ => D ^ n * Real.exp (-q * n ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => D * Real.exp (-q * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => Real.exp (-q * n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hq))
    simpa using this.const_mul D
  have hev : ∀ᶠ n : ℕ in atTop, D * Real.exp (-q * n) ≤ 1 / 2 :=
    h1.eventually (ge_mem_nhds (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [hev] with n hn
  calc D ^ n * Real.exp (-q * n ^ 2) = (D * Real.exp (-q * n)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) hn n

/-- Countable covers by two families whose `q`-dimensional costs tend to zero show that the
`q`-dimensional Hausdorff measure vanishes. The diameters are bounded by the costs. -/
theorem hausdorffMeasure_eq_zero_of_covers {q : ℝ} (hq : 0 < q) {s : Set ℝ}
    {κ₁ κ₂ : ℕ → Type*} [∀ n, Countable (κ₁ n)] [∀ n, Countable (κ₂ n)]
    (t₁ : ∀ n, κ₁ n → Set ℝ) (t₂ : ∀ n, κ₂ n → Set ℝ)
    (hcov : ∀ n, s ⊆ (⋃ i, t₁ n i) ∪ ⋃ i, t₂ n i) {c : ℕ → ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 0))
    (hsum : ∀ n, ∑' i, Metric.ediam (t₁ n i) ^ q + ∑' i, Metric.ediam (t₂ n i) ^ q ≤ c n) :
    Measure.hausdorffMeasure q s = 0 := by
  let t : ∀ n, κ₁ n ⊕ κ₂ n → Set ℝ := fun n => Sum.elim (t₁ n) (t₂ n)
  have hsum' (n : ℕ) : ∑' i, Metric.ediam (t n i) ^ q ≤ c n := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact hsum n
  have hdiam (n : ℕ) (i : κ₁ n ⊕ κ₂ n) : Metric.ediam (t n i) ≤ c n ^ q⁻¹ := by
    calc Metric.ediam (t n i) = (Metric.ediam (t n i) ^ q) ^ q⁻¹ :=
          (ENNReal.rpow_rpow_inv hq.ne' _).symm
      _ ≤ c n ^ q⁻¹ :=
          ENNReal.rpow_le_rpow ((ENNReal.le_tsum i).trans (hsum' n)) (inv_nonneg.2 hq.le)
  have hr : Tendsto (fun n => c n ^ q⁻¹) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0).comp hc
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at this
  have hcov' (n : ℕ) : s ⊆ ⋃ i, t n i := by
    intro x hx
    rcases hcov n hx with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨Sum.inr i, hi⟩
  apply le_antisymm _ zero_le
  calc Measure.hausdorffMeasure q s
      ≤ liminf (fun n => ∑' i, Metric.ediam (t n i) ^ q) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum q s _ hr t (Eventually.of_forall hdiam)
          (Eventually.of_forall hcov')
    _ ≤ liminf c atTop := liminf_le_liminf (Eventually.of_forall hsum')
    _ = 0 := hc.liminf_eq

end SmoothDimensionDrop.SparseCover
