module

public import SmoothDimensionDrop.CloseWordsCover
public import SmoothDimensionDrop.CloseWordsCodes

@[expose] public section

/-! Counting words in a dyadic size class. If distinct words of equal length are never
`η`-close, the words of length `n` with `r / 2 < ‖w‖ ≤ r` number at most `C₂ r ^ (-t)`,
where `t = dim_H K` and `C₂` does not depend on `n` or `r`. -/

namespace SmoothDimensionDrop.CloseWords

open Set Filter Topology

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- Words of length `n` have size at least `a ^ n` when `a` bounds the generator
derivatives from below. -/
theorem pow_length_le_word_lip (hf : ∀ i, RegularBranch α (f i)) {a : ℝ} (ha : 0 ≤ a)
    (hlow : ∀ i x, x ∈ I → a ≤ |derivWithin (f i) I x|) (w : List ι) :
    a ^ w.length ≤ intervalLip (wordMap f w) := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hder : ∀ v : List ι, ∀ x ∈ I, a ^ v.length ≤ |derivWithin (wordMap f v) I x| := by
    intro v
    induction v with
    | nil =>
      intro x hx
      simp [wordMap_nil, derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
    | cons i v ih =>
      intro x hx
      rw [List.length_cons, pow_succ', IntervalGeometry.word_derivative hf i v hx, abs_mul]
      exact mul_le_mul (hlow i _ (IntervalGeometry.word_mapsTo hf v hx)) (ih x hx)
        (pow_nonneg ha _) (abs_nonneg _)
  exact (hder w 0 h0).trans
    (ConformalPressure.derivative_le_lip (IntervalGeometry.word_contDiffOn hf w) h0)

/-- Word maps of contracting generators have size at most `1`. -/
theorem word_lip_le_one (hf : ∀ i, RegularBranch α (f i)) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hLip : ∀ i, intervalLip (f i) ≤ b) (w : List ι) : intervalLip (wordMap f w) ≤ 1 := by
  unfold intervalLip
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  rw [div_le_one (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  exact (IntervalGeometry.word_distance hf hb hLip w hx hy).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb hb1))

/-- Every `x ∈ (0, 1]` lies in a dyadic class `(2 ^ (-(j+1)), 2 ^ (-j)]`. -/
theorem exists_dyadic_scale {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < x ∧ x ≤ (1 / 2) ^ j := by
  classical
  have hex : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < x := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨j, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans_lt hj⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · simpa using hx1
  · have := Nat.find_min hex (show k < Nat.find hex by omega)
    exact not_lt.mp this

variable [Fintype ι] [Nonempty ι]

/-- Pigeonhole for one dyadic class. If distinct words of equal length are never `η`-close,
then a set of words of length `n` with `r / 2 < ‖w‖ ≤ r` has at most `C₂ r ^ (-t)` elements.
The words are sorted by the ball of a cover of `K` containing `f_w z₀` and by their codes. -/
theorem card_scale_le (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) {η : ℝ}
    (hη : 0 < η)
    (hno : ∀ u w : List ι, u.length = w.length → u ≠ w → ¬ PositiveMeasure.Close f η u w) :
    ∃ C₂ : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ n : ℕ, ∀ S : Finset (Fin n → ι),
      (∀ w ∈ S, r / 2 < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ r) →
      (S.card : ℝ) ≤ C₂ * r ^ (-t) := by
  classical
  obtain ⟨C₁, -, hcover⟩ := exists_cover hα hf hK ht hdim
  obtain ⟨C, hC, hH⟩ := word_derivWithin_holder hα hf
  obtain ⟨Q, hQ, hCQ⟩ := exists_grid_size (C := C) hα (by positivity : 0 < η / 8)
  obtain ⟨z₀, hz₀⟩ := hK.nonempty
  have hz₀I : z₀ ∈ I := hK.subset_I hz₀
  refine ⟨C₁ * (codeBox Q ⌈2 / (η / 8)⌉₊).card, fun r hr hr1 n S hS => ?_⟩
  obtain ⟨Z, hZcard, hZ⟩ := hcover r hr hr1
  have hcen : ∀ w : Fin n → ι, ∃ z ∈ Z, |wordMap f (List.ofFn w) z₀ - z| ≤ r :=
    fun w => hZ _ (hK.wordMap_mem _ hz₀)
  choose zc hzc hzr using hcen
  let φ : (Fin n → ι) → ℝ × (ℤ × (Fin (Q + 1) → ℤ)) := fun w =>
    (zc w, code (wordMap f (List.ofFn w)) Q r (η / 8) (zc w))
  have hmaps : Set.MapsTo φ S
      ((Z ×ˢ codeBox Q ⌈2 / (η / 8)⌉₊ : Finset (ℝ × (ℤ × (Fin (Q + 1) → ℤ)))) : Set _) := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_product]
    have hgw := IntervalGeometry.word_contDiffOn hf (List.ofFn w)
    refine ⟨hzc w, code_mem_codeBox hr (by positivity) ?_ fun x hx =>
      (ConformalPressure.derivative_le_lip hgw hx).trans (hS w hw).2⟩
    have h1 := IntervalGeometry.lip_bound hgw (x := 0) (y := z₀) ⟨le_rfl, zero_le_one⟩ hz₀I
    have hz1 : |0 - z₀| ≤ 1 := by
      rw [zero_sub, abs_neg, abs_of_nonneg hz₀I.1]
      exact hz₀I.2
    have h2 : intervalLip (wordMap f (List.ofFn w)) * |0 - z₀| ≤ r :=
      (mul_le_mul (hS w hw).2 hz1 (abs_nonneg _) hr.le).trans_eq (mul_one r)
    have t := abs_sub_le (wordMap f (List.ofFn w) 0) (wordMap f (List.ofFn w) z₀) (zc w)
    linarith [hzr w]
  have hinj : Set.InjOn φ S := by
    intro w hw w' hw' he
    by_contra hne
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨hz, hcode⟩ := he
    rw [← hz] at hcode
    exact hno (List.ofFn w) (List.ofFn w') (by simp) (fun h => hne (List.ofFn_injective h))
      (close_of_code_eq hf hα hC hH hη hQ hCQ hr (hS w hw).1 (hS w hw).2 (hS w' hw').2 hcode)
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product] at hcard
  calc (S.card : ℝ) ≤ (Z.card : ℝ) * (codeBox Q ⌈2 / (η / 8)⌉₊).card := by exact_mod_cast hcard
    _ ≤ C₁ * r ^ (-t) * (codeBox Q ⌈2 / (η / 8)⌉₊).card :=
        mul_le_mul_of_nonneg_right hZcard (Nat.cast_nonneg _)
    _ = _ := by ring

end SmoothDimensionDrop.CloseWords
