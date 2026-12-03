module

public import SmoothDimensionDrop.NearIdentityChainsImage

@[expose] public section

/-! A chain contains many disjoint cylinders: points of the chain near an arithmetic
progression of step `3 (g + 2 D lamHi)` carry pairwise disjoint cylinders of size at least
`lamLo`, so the packing bound applies. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry PositiveMeasure

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- The number of points of an arithmetic progression of step `G` in an interval of length
`ℓ`. -/
theorem exists_progression_count {ℓ G : ℝ} (hℓ : 0 ≤ ℓ) (hG : 0 < G) :
    ∃ n : ℕ, ℓ / G ≤ n ∧ ∀ i : ℕ, i < n → (i : ℝ) * G ≤ ℓ := by
  refine ⟨⌊ℓ / G⌋₊ + 1, ?_, fun i hi => ?_⟩
  · push_cast
    exact (Nat.lt_floor_add_one _).le
  · have h1 : (i : ℝ) ≤ ⌊ℓ / G⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hi
    have h2 := Nat.floor_le (div_nonneg hℓ hG.le)
    have h3 : (i : ℝ) ≤ ℓ / G := h1.trans h2
    rwa [le_div_iff₀ hG] at h3

/-- A cylinder `f_W(K)` lies within `D |f_W'(z₀)|` of `f_W z₀`. -/
theorem cylinder_near (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K) {z₀ : ℝ}
    (hz₀ : z₀ ∈ K) {D : ℝ}
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    (W : List ι) : ∀ z ∈ wordMap f W '' K,
      |z - wordMap f W z₀| ≤ D * |derivWithin (wordMap f W) I z₀| := by
  rintro _ ⟨z', hz', rfl⟩
  have hz'I := hK.subset_I hz'
  have hz₀I := hK.subset_I hz₀
  have h1 := lip_bound (word_contDiffOn hf W) hz'I hz₀I
  have h2 : |z' - z₀| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [hz'I.2, hz₀I.1], by linarith [hz₀I.2, hz'I.1]⟩
  have h3 := lip_le_deriv hf hdist W hz₀I
  have h4 := lip_pos hf W
  calc _ ≤ intervalLip (wordMap f W) * |z' - z₀| := h1
    _ ≤ intervalLip (wordMap f W) * 1 := mul_le_mul_of_nonneg_left h2 h4.le
    _ ≤ _ := by rw [mul_one]; exact h3

/-- The packing bound applied to a chain. -/
theorem chain_packing (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K) {z₀ : ℝ}
    (hz₀ : z₀ ∈ K) {D : ℝ} (hD : 1 ≤ D)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    {t C : ℝ} (hpack : Packing f K t C) {lo hi g lamLo lamHi : ℝ}
    (hch : IsChain f z₀ lo hi g lamLo lamHi) (hlo : lo ≤ hi) (hg : 0 < g) (hlamLo : 0 < lamLo) :
    (hi - lo) / (3 * (g + 2 * D * lamHi)) * lamLo ^ t ≤ C * (hi - lo + D * lamHi) ^ t := by
  classical
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hz₀I := hK.subset_I hz₀
  have hlamHi : 0 < lamHi := by
    obtain ⟨W, -, -, h1, h2⟩ := hch.2 lo ⟨le_rfl, hlo⟩
    linarith
  set ℓ := hi - lo with hℓdef
  have hℓ : 0 ≤ ℓ := sub_nonneg.2 hlo
  set G := g + 2 * D * lamHi with hGdef
  have hG : 0 < G := by positivity
  obtain ⟨n, hn, hpts⟩ := exists_progression_count hℓ (by positivity : 0 < 3 * G)
  have hpt : ∀ i : Fin n, lo + 3 * (i : ℝ) * G ∈ Icc lo hi := by
    intro i
    have h := hpts i i.isLt
    constructor
    · have : 0 ≤ 3 * (i : ℝ) * G := by positivity
      linarith
    · linarith
  choose W hW using fun i : Fin n => hch.2 _ (hpt i)
  have hsep : ∀ i j : Fin n, i ≠ j →
      g + 6 * D * lamHi ≤ |wordMap f (W i) z₀ - wordMap f (W j) z₀| := by
    intro i j hij
    have hij' : 1 ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hx : |(lo + 3 * (i : ℝ) * G) - (lo + 3 * (j : ℝ) * G)| = 3 * G * |(i : ℝ) - j| := by
      rw [show lo + 3 * (i : ℝ) * G - (lo + 3 * (j : ℝ) * G) = 3 * G * ((i : ℝ) - j) by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * G)]
    have h1 := abs_sub_le (lo + 3 * (i : ℝ) * G) (wordMap f (W i) z₀) (lo + 3 * (j : ℝ) * G)
    have h2 := abs_sub_le (wordMap f (W i) z₀) (wordMap f (W j) z₀) (lo + 3 * (j : ℝ) * G)
    have h3 := (hW i).2.1
    have h4 := (hW j).2.1
    rw [abs_sub_comm] at h4
    have h5 : 3 * G * 1 ≤ 3 * G * |(i : ℝ) - j| := mul_le_mul_of_nonneg_left hij' (by positivity)
    linarith
  have hcyl : ∀ i : Fin n, ∀ z ∈ wordMap f (W i) '' K,
      |z - wordMap f (W i) z₀| ≤ D * lamHi := fun i z hz =>
    (cylinder_near hf hK hz₀ hdist (W i) z hz).trans
      (mul_le_mul_of_nonneg_left (hW i).2.2.2 hD0.le)
  have hinj : Function.Injective W := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, abs_zero] at h
    have : 0 < g + 6 * D * lamHi := by positivity
    linarith
  have hcard : (Finset.univ.image W).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmain := hpack (Finset.univ.image W) lo (ℓ + D * lamHi) lamLo hlamLo
    (by positivity) ?size ?ball ?disj
  · rw [hcard] at hmain
    calc ℓ / (3 * G) * lamLo ^ t ≤ n * lamLo ^ t :=
          mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlamLo.le _)
      _ ≤ _ := hmain
  case size =>
    intro V hV
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    exact (hW i).2.2.1.trans (deriv_le_lip hf _ hz₀I)
  case ball =>
    intro V hV
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    intro z hz
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h1 := hcyl i z hz
    have h2 := (hW i).1
    have h3 := abs_sub_le z (wordMap f (W i) z₀) lo
    have h4 : |wordMap f (W i) z₀ - lo| ≤ ℓ := by
      rw [abs_of_nonneg (by linarith [h2.1])]
      linarith [h2.2]
    linarith
  case disj =>
    intro V hV V' hV' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV')
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    have h1 := hcyl i z hz
    have h2 := hcyl j z hz'
    have h3 := hsep i j hij
    have h4 := abs_sub_le (wordMap f (W i) z₀) z (wordMap f (W j) z₀)
    rw [abs_sub_comm] at h1
    have : 0 < g + 4 * D * lamHi := by positivity
    linarith

end SmoothDimensionDrop.NearIdentityChains
