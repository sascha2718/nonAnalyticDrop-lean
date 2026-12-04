module

public import SmoothDimensionDrop.CloseWordsCodes

@[expose] public section

/-! Counting words in a size class. If distinct words are never `η`-close, the words of length
`n` with `a r < ‖w‖ ≤ r` contribute at most `C` to the partition sum at `t = dim_H K`, where `C`
does not depend on `n` or `r`. -/

namespace SmoothDimensionDrop.CloseWords

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-- Pigeonhole for one size class. If distinct words are never `η`-close, then a set of words
of length `n` with `a r < ‖w‖ ≤ r` has `∑ ‖w‖ ^ t ≤ C`. The words are sorted by a point of an
`r`-net of `K` near `f_w z₀` and by their codes. -/
theorem sum_scale_le (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {t : ℝ} (ht : 0 < t) (hdim : dimH K = ENNReal.ofReal t) {η : ℝ}
    (hη : 0 < η)
    (hno : ∀ u w : List ι, u ≠ w → ¬ PositiveMeasure.Close f η u w)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ n : ℕ, ∀ S : Finset (Fin n → ι),
      (∀ w ∈ S, a * r < intervalLip (wordMap f (List.ofFn w)) ∧
        intervalLip (wordMap f (List.ofFn w)) ≤ r) →
      ∑ w ∈ S, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ C := by
  obtain ⟨C₁, hcover⟩ := IntervalGeometry.exists_cover hα hf hK ht.le hdim.le
  obtain ⟨C, hC, hH⟩ := IntervalGeometry.word_derivWithin_holder hα hf
  obtain ⟨Q, hQ, hCQ⟩ := exists_grid_size (C := C) hα (by positivity : 0 < η * a / 4)
  obtain ⟨z₀, hz₀⟩ := hK.nonempty
  set M := ⌈2 / (η * a / 4)⌉₊
  refine ⟨C₁ * (codeBox Q M).card, fun r hr hr1 n S hS => ?_⟩
  obtain ⟨Z, hZcard, hZ⟩ := hcover r hr hr1
  choose zc hzc hzr using fun w : Fin n → ι => hZ _ (hK.wordMap_mem (List.ofFn w) hz₀)
  have hM : 2 * r ≤ M * (η * a / 4 * r) :=
    calc 2 * r = 2 / (η * a / 4) * (η * a / 4 * r) := by field_simp
      _ ≤ M * (η * a / 4 * r) := by gcongr; exact Nat.le_ceil _
  let φ : (Fin n → ι) → ℝ × (ℤ × (Fin (Q + 1) → ℤ)) := fun w =>
    (zc w, code (wordMap f (List.ofFn w)) Q (η * a / 4 * r) z₀ (zc w))
  have hmaps : Set.MapsTo φ S (Z ×ˢ codeBox Q M : Finset _) := fun w hw =>
    Finset.mem_product.mpr ⟨hzc w, code_mem_codeBox (by positivity) (by linarith [hzr w])
      fun x hx => ((IntervalGeometry.derivative_le_lip (IntervalGeometry.word_contDiffOn hf _)
        hx).trans (hS w hw).2).trans (by linarith)⟩
  have hinj : Set.InjOn φ S := by
    intro w hw w' hw' he
    by_contra hne
    obtain ⟨hz, hcode⟩ := Prod.mk.inj he
    rw [← hz] at hcode
    exact hno (List.ofFn w) (List.ofFn w') (fun h => hne (List.ofFn_injective h))
      (close_of_code_eq hf hα hC hH hη ha hQ hCQ hr (hK.subset_I hz₀) (hS w hw).1 (hS w hw).2
        (hS w' hw').2 hcode)
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product] at hcard
  calc ∑ w ∈ S, intervalLip (wordMap f (List.ofFn w)) ^ t ≤ ∑ _w ∈ S, r ^ t :=
        Finset.sum_le_sum fun w hw => Real.rpow_le_rpow
          ((by positivity : 0 < a * r).trans (hS w hw).1).le (hS w hw).2 ht.le
    _ = S.card * r ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.card * (codeBox Q M).card * r ^ t := by gcongr; exact_mod_cast hcard
    _ ≤ C₁ * (codeBox Q M).card := by rw [mul_right_comm]; gcongr

end SmoothDimensionDrop.CloseWords
