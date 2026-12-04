module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Estimates for Lemma 3.1: the block sum weighted by the letters `inr` and a superexponential
decay. -/

namespace SmoothDimensionDrop.SparseCover

open Filter Topology IntervalGeometry

variable {ι κ : Type*}

/-- The weighted sum over blocks of length `ℓ`. Blocks without letters `inr` contribute the
partition sum of the original system, every other block contributes at most `θ`. -/
theorem block_sum_le [Fintype ι] [Fintype κ] {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ}
    (hF : ∀ a, C1Branch (Sum.elim f g a)) {q θ : ℝ} (hq : 0 < q) (hθ : 0 ≤ θ)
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
  have hG : ∑ u ∈ G, c u = ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q := by
    rw [Finset.sum_image fun x _ y _ h => Sum.inl_injective.comp_left h]
    simp only [c, ← List.map_ofFn, wordMap_map_inl, List.countP_map]
    simp [Function.comp_def]
  have hGc : ∀ u ∈ Gᶜ, c u ≤ θ := by
    intro u hu
    obtain ⟨i, hi⟩ : ∃ i, (u i).isRight = true := by
      by_contra! hcon
      choose u₀ hu₀ using fun i => Sum.isLeft_iff.1 (by simpa using hcon i)
      exact Finset.mem_compl.1 hu
        (Finset.mem_image.2 ⟨u₀, Finset.mem_univ _, funext fun i => (hu₀ i).symm⟩)
    exact (mul_le_of_le_one_left (pow_nonneg hθ _)
      (Real.rpow_le_one (intervalLip_nonneg _) (intervalLip_le_one hF _) hq.le)).trans
      (pow_le_of_le_one hθ hθ1 (List.countP_pos_iff.2 ⟨u i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩).ne')
  rw [← Finset.sum_add_sum_compl G c, hG]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ hGc).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  gcongr
  exact_mod_cast Finset.card_le_univ _

/-- `D^n e^{-q n²} → 0`. -/
theorem tendsto_pow_mul_exp_neg_sq {D q : ℝ} (hD : 0 ≤ D) (hq : 0 < q) :
    Tendsto (fun n : ℕ => D ^ n * Real.exp (-q * n ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => D * Real.exp (-q * n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hq))).const_mul D
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  calc D ^ n * Real.exp (-q * n ^ 2) = (D * Real.exp (-q * n)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) hn n

end SmoothDimensionDrop.SparseCover
