module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! Covering numbers of a `C^{1+α}` interval attractor at the critical exponent. For small `r`
the attractor is covered by at most a constant multiple of `r ^ (-t)` balls of radius `r`,
where `t = dim_H K`. -/

namespace SmoothDimensionDrop.CloseWords

open Set Filter Topology
open scoped ENNReal NNReal

/-- A maximal separated subset is a net. If every finite subset of `K` with pairwise
distances greater than `δ ≥ 0` has at most `N` points, then `K` lies in the
`δ`-neighbourhood of a set of at most `N` points. -/
theorem exists_net_of_card_le {K : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ}
    (h : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ K → (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ < |x - y|) →
      F.card ≤ N) :
    ∃ Z : Finset ℝ, Z.card ≤ N ∧ ∀ x ∈ K, ∃ z ∈ Z, |x - z| ≤ δ := by
  classical
  let P : ℕ → Prop := fun m => ∃ F : Finset ℝ, (F : Set ℝ) ⊆ K ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ < |x - y|) ∧ F.card = m
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨F, hFK, hFsep, hFcard⟩ : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨F, hFcard ▸ Nat.findGreatest_le N, fun x hx => ?_⟩
  by_contra hfar
  push Not at hfar
  have hxF : x ∉ F := fun hxF => by
    have := hfar x hxF
    rw [sub_self, abs_zero] at this
    linarith
  have hsep : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → δ < |a - b| := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact hfar b hb'
    · rw [hb', abs_sub_comm]; exact hfar a ha'
    · exact hFsep a ha' b hb' hab
  have hsub : ((insert x F : Finset ℝ) : Set ℝ) ⊆ K := by
    rw [Finset.coe_insert]
    exact insert_subset hx hFK
  have hcard : (insert x F).card = F.card + 1 := Finset.card_insert_of_notMem hxF
  have hle : F.card + 1 ≤ N := hcard ▸ h _ hsub hsep
  have hP : P (F.card + 1) := ⟨insert x F, hsub, hsep, hcard⟩
  have := Nat.le_findGreatest hle hP
  omega

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The implicit packing bound at the critical exponent `t = dim_H K`: a finite subset of
`K` with pairwise distances greater than `3 ρ` has at most `(c ρ) ^ (-t)` points. -/
theorem card_mul_rpow_le_one (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → c * ρ < 1 → ∀ F : Finset ℝ,
      (F : Set ℝ) ⊆ K → (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * ρ < |x - y|) →
        (F.card : ℝ) * (c * ρ) ^ t ≤ 1 := by
  obtain ⟨c, hc, hcyl⟩ := IntervalGeometry.small_cylinders hα hf hK
  have h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z| := by
    intro x hx r hr hr₁
    obtain ⟨w, hw, hbi⟩ := hcyl x hx r hr hr₁
    exact ⟨wordMap f w, fun z hz => ⟨hK.wordMap_mem w hz, hw (hK.subset_I hz)⟩,
      fun y hy z hz => hbi y (hK.subset_I hy) z (hK.subset_I hz)⟩
  refine ⟨c, hc, fun ρ hρ hρ1 hcρ F hFK hsep => ?_⟩
  have hlt : ∀ s : ℝ, t < s → (F.card : ℝ) * (c * ρ) ^ s < 1 := by
    intro s hs
    have hs0 : 0 < s := ht.trans hs
    have hdim' : dimH K < ((s.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [hdim]
      exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr hs
    have := Implicit.card_mul_rpow_lt_one hK.isCompact h (t := s.toNNReal)
      (Real.toNNReal_pos.mpr hs0) hdim' hρ hρ1 hc hcρ F hFK hsep
    rwa [Real.coe_toNNReal _ hs0.le] at this
  have htend : Tendsto (fun s => (F.card : ℝ) * (c * ρ) ^ s) (𝓝[>] t)
      (𝓝 ((F.card : ℝ) * (c * ρ) ^ t)) :=
    ((Real.continuousAt_const_rpow (mul_pos hc hρ).ne').tendsto.const_mul _).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => (hlt s hs).le)

/-- Covering numbers at the critical exponent. There is `C₁` such that for every
`0 < r ≤ 1` the attractor is covered by at most `C₁ r ^ (-t)` closed `r`-balls. -/
theorem exists_cover (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ Z : Finset ℝ,
      (Z.card : ℝ) ≤ C₁ * r ^ (-t) ∧ ∀ x ∈ K, ∃ z ∈ Z, |x - z| ≤ r := by
  obtain ⟨c, hc, hpack⟩ := card_mul_rpow_le_one hα hf hK ht hdim
  set r₂ : ℝ := 1 / (2 * (c + 1)) with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂1 : r₂ ≤ 1 := by
    rw [hr₂, div_le_one (by positivity)]
    linarith
  have hcr₂ : c * r₂ < 1 := by
    rw [hr₂, mul_one_div, div_lt_one (by positivity)]
    linarith
  refine ⟨(c * r₂ / 3) ^ (-t), by positivity, fun r hr hr1 => ?_⟩
  set s := min r r₂ with hs
  have hs0 : 0 < s := lt_min hr hr₂0
  have hsr : s ≤ r := min_le_left _ _
  have hsr₂ : s ≤ r₂ := min_le_right _ _
  have hρ0 : 0 < s / 3 := by positivity
  have hρ1 : s / 3 < 1 := by linarith
  have hcρ : c * (s / 3) < 1 := by
    have := mul_le_mul_of_nonneg_left hsr₂ hc.le
    nlinarith
  have hcρ0 : 0 < c * (s / 3) := by positivity
  have hcard : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ K →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → s < |x - y|) → F.card ≤ ⌊(c * (s / 3)) ^ (-t)⌋₊ := by
    intro F hFK hFsep
    apply Nat.le_floor
    have h1 := hpack (s / 3) hρ0 hρ1 hcρ F hFK (fun x hx y hy hxy => by
      have := hFsep x hx y hy hxy
      linarith)
    rw [Real.rpow_neg hcρ0.le, ← one_div, le_div_iff₀ (by positivity)]
    exact h1
  obtain ⟨Z, hZcard, hZcov⟩ := exists_net_of_card_le hs0.le hcard
  refine ⟨Z, ?_, fun x hx => ?_⟩
  · have hsrr : r₂ * r ≤ s := by
      rcases le_total r r₂ with h | h
      · rw [hs, min_eq_left h]
        exact mul_le_of_le_one_left hr.le hr₂1
      · rw [hs, min_eq_right h]
        exact mul_le_of_le_one_right hr₂0.le hr1
    calc (Z.card : ℝ) ≤ ⌊(c * (s / 3)) ^ (-t)⌋₊ := by exact_mod_cast hZcard
      _ ≤ (c * (s / 3)) ^ (-t) := Nat.floor_le (by positivity)
      _ ≤ (c * r₂ / 3 * r) ^ (-t) := by
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          nlinarith
      _ = (c * r₂ / 3) ^ (-t) * r ^ (-t) := Real.mul_rpow (by positivity) hr.le
  · obtain ⟨z, hz, hxz⟩ := hZcov x hx
    exact ⟨z, hz, hxz.trans hsr⟩

end SmoothDimensionDrop.CloseWords
