module

public import SmoothDimensionDrop.NearIdentityChainsImage
public import SmoothDimensionDrop.PositiveMeasureDefs

@[expose] public section

/-! A chain contains many disjoint cylinders: points of the chain near an arithmetic
progression of step `3 (γ lamHi + 2 D lamHi)` carry pairwise disjoint cylinders of size at least
`lamLo`, so the packing bound applies. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry PositiveMeasure

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The packing bound applied to a chain of spread `ℓ = hi - lo` at least its gap `γ lamHi`:
`ℓ lamLo^t ≤ 3 C M^(1+t) γ lamHi ℓ^t` with `M = 1 + 2 D / γ`. -/
theorem chain_packing (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {D : ℝ} (hD : 0 < D) (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    {t C : ℝ} (hpack : Packing f K t C) {lo hi γ lamLo lamHi : ℝ}
    (hch : IsChain f lo hi γ lamLo lamHi) (hγ : 0 < γ) (hlamLo : 0 < lamLo)
    (hlamHi : 0 < lamHi) (hgℓ : γ * lamHi ≤ hi - lo) :
    (hi - lo) * lamLo ^ t ≤
      3 * C * (1 + 2 * D / γ) * (1 + 2 * D / γ) ^ t * (γ * lamHi) * (hi - lo) ^ t := by
  classical
  set ℓ := hi - lo
  set M := 1 + 2 * D / γ with hMdef
  set G := γ * lamHi + 2 * D * lamHi with hGdef
  have hGM : G = M * (γ * lamHi) := by rw [hGdef, hMdef]; field_simp
  have hℓ : 0 < ℓ := (by positivity : 0 < γ * lamHi).trans_le hgℓ
  have hG : 0 < G := by positivity
  have h0 : (0 : ℝ) ∈ I := unitInterval.zero_mem
  -- Points of the chain near the progression `lo + 3 i G`, `i < n`.
  set n := ⌈ℓ / (3 * G)⌉₊
  have hpt : ∀ i : Fin n, lo + 3 * i * G ∈ Icc lo hi := fun i => by
    have := (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp i.isLt)
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
  choose W hW using fun i : Fin n => hch.2 _ (hpt i)
  have hcyl : ∀ i : Fin n, ∀ z ∈ wordMap f (W i) '' K,
      |z - wordMap f (W i) 0| ≤ D * lamHi := by
    rintro i _ ⟨z, hz, rfl⟩
    have hzI := hK.subset_I hz
    calc _ ≤ D * lamHi * |z - 0| := (convex_Icc 0 1).norm_image_sub_le_of_norm_derivWithin_le
          ((word_contDiffOn hf _).differentiableOn one_ne_zero)
          (fun ξ hξ => (hdist _ ξ hξ 0 h0).trans (mul_le_mul_of_nonneg_left (hW i).2.2.2 hD.le))
          h0 hzI
      _ ≤ D * lamHi := mul_le_of_le_one_right (by positivity) (Real.dist_le_of_mem_Icc_01 hzI h0)
  have hsep : ∀ i j : Fin n, i ≠ j →
      2 * D * lamHi < |wordMap f (W i) 0 - wordMap f (W j) 0| := by
    intro i j hij
    wlog h : i < j generalizing i j
    · rw [abs_sub_comm]; exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)
    have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hW i).2.1
    obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hW j).2.1
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 3 * G),
      mul_pos hγ hlamHi, mul_pos hD hlamHi]
  have hinj : Function.Injective W := fun i j h => not_ne_iff.mp fun hne =>
    not_le.mpr (hsep i j hne) (by rw [h, sub_self, abs_zero]; positivity)
  have hmain := hpack (Finset.univ.image W) lo (M * ℓ) lamLo hlamLo (by positivity) ?size ?ball
    ?disj
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Real.mul_rpow (by positivity) hℓ.le] at hmain
    have hn : ℓ ≤ 3 * G * n :=
      (div_le_iff₀' (by positivity)).mp (Nat.le_ceil (ℓ / (3 * G)))
    calc ℓ * lamLo ^ t ≤ 3 * G * n * lamLo ^ t :=
          mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlamLo.le _)
      _ ≤ 3 * G * (C * (M ^ t * ℓ ^ t)) := by rw [mul_assoc]; gcongr
      _ = _ := by rw [hGM]; ring
  case size =>
    intro V hV
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    exact (hW i).2.2.1.trans (derivative_le_lip (word_contDiffOn hf _) h0)
  case ball =>
    intro V hV z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨h1, h1'⟩ := abs_le.mp (hcyl i z hz)
    obtain ⟨h2, h2'⟩ := (hW i).1
    have hDH : D * lamHi ≤ 2 * D / γ * ℓ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      linarith [mul_le_mul_of_nonneg_left hgℓ (by positivity : (0 : ℝ) ≤ 2 * D),
        mul_pos (mul_pos hD hlamHi) hγ]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hMdef]
    constructor <;> linarith
  case disj =>
    intro V hV V' hV' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV')
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have := hsep i j fun h => hne (by rw [h])
    linarith [abs_sub_le (wordMap f (W i) 0) z (wordMap f (W j) 0), hcyl i z hz,
      abs_sub_comm z (wordMap f (W i) 0), hcyl j z hz']

end SmoothDimensionDrop.NearIdentityChains
