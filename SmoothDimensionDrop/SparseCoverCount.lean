module

public import SmoothDimensionDrop.SparseCoverWords
public import SmoothDimensionDrop.Gaps

@[expose] public section

/-! Return times in Lemma 3.1: an admissible coding whose orbit avoids the sets `U j`,
`j ≥ n`, has at most `2 n` letters `inr` among its first `n L` letters. -/

namespace SmoothDimensionDrop.SparseCover

open Set

variable {ι κ σ : Type*}

/-- The orbit point `f_{w_{≥i}}(y)` is the image of the later orbit point `f_{w_{≥i'}}(y)`
under the intermediate word. -/
theorem wordMap_drop_eq (F : σ → ℝ → ℝ) (w : List σ) (y : ℝ) {i i' : ℕ} (hii' : i ≤ i') :
    wordMap F (w.drop i) y =
      wordMap F ((w.drop i).take (i' - i)) (wordMap F (w.drop i') y) := by
  conv_lhs => rw [← List.take_append_drop (i' - i) (w.drop i)]
  rw [wordMap_append, List.drop_drop, Nat.add_sub_cancel' hii']
  rfl

/-- Two visits of an orbit to `U j` are at least `2^(j+1) L` steps apart. -/
theorem gap {F : σ → ℝ → ℝ} {U : ℕ → Set ℝ} {L : ℕ}
    (hret : ∀ j (h : List σ), h ≠ [] → h.length < 2 ^ (j + 1) * L →
      Disjoint (wordMap F h '' U j) (U j))
    {w : List σ} {y : ℝ} {j i i' : ℕ} (hii' : i < i') (hi' : i' ≤ w.length)
    (hi : wordMap F (w.drop i) y ∈ U j) (hiU : wordMap F (w.drop i') y ∈ U j) :
    i + 2 ^ (j + 1) * L ≤ i' := by
  by_contra hlt
  have hlen : ((w.drop i).take (i' - i)).length = i' - i := by
    simp only [List.length_take, List.length_drop]
    omega
  have hne : (w.drop i).take (i' - i) ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen
    omega
  have hd := hret j _ hne (by omega)
  rw [wordMap_drop_eq F w y hii'.le] at hi
  exact Set.disjoint_left.mp hd ⟨_, hiU, rfl⟩ hi

/-- `∑_{j < J} ⌊n / 2^(j+1)⌋ + ⌊n / 2^J⌋ ≤ n`. -/
theorem sum_div_two_pow_le (n : ℕ) :
    ∀ J, ∑ j ∈ Finset.range J, n / 2 ^ (j + 1) + n / 2 ^ J ≤ n
  | 0 => by simp
  | J + 1 => by
    have ih := sum_div_two_pow_le n J
    rw [Finset.sum_range_succ]
    have : n / 2 ^ (J + 1) + n / 2 ^ (J + 1) ≤ n / 2 ^ J := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    omega

/-- Counting the letters `inr`. In an admissible coding of length `n L`
whose orbit points avoid every `U j` with `j ≥ n`, each letter `inr` is applied at a point of
some `U j` with `j < n`, and the orbit visits `U j` at most `n / 2^(j+1) + 1` times. -/
theorem countP_isRight_le {F : ι ⊕ κ → ℝ → ℝ} {U : ℕ → Set ℝ} {L n : ℕ} (hL : 0 < L)
    (hret : ∀ j (h : List (ι ⊕ κ)), h ≠ [] → h.length < 2 ^ (j + 1) * L →
      Disjoint (wordMap F h '' U j) (U j))
    {w : List (ι ⊕ κ)} (hw : w.length = n * L) {y : ℝ} (hadm : Adm F (⋃ j, U j) w y)
    (hB : ∀ k ≤ w.length, ∀ j, wordMap F (w.drop k) y ∈ U j → j < n) :
    w.countP (fun a => a.isRight) ≤ 2 * n := by
  classical
  rw [countP_eq_card]
  let T : ℕ → Finset (Fin w.length) := fun j =>
    Finset.univ.filter fun i => wordMap F (w.drop ((i : ℕ) + 1)) y ∈ U j
  have hsub : (Finset.univ.filter fun i : Fin w.length => w[(i : ℕ)].isRight = true) ⊆
      (Finset.range n).biUnion T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hadm.mem i i.2 hi)
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (hB _ i.2 j hj), by simp [T, hj]⟩
  have hT (j : ℕ) : (T j).card ≤ n / 2 ^ (j + 1) + 1 := by
    have h := Gaps.card_le_of_gap (n := w.length) (L := 2 ^ (j + 1) * L) (by positivity) (T j)
      (by
        intro k hk k' hk' hkk'
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
        have := gap hret (Nat.succ_lt_succ (Fin.lt_def.mp hkk')) k'.2 hk hk'
        omega)
    refine h.trans (le_of_eq ?_)
    rw [hw, Nat.mul_div_mul_right _ _ hL]
  calc _ ≤ ((Finset.range n).biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range n, (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range n, (n / 2 ^ (j + 1) + 1) := Finset.sum_le_sum fun j _ => hT j
    _ ≤ 2 * n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have := le_trans (Nat.le_add_right _ _) (sum_div_two_pow_le n n)
      omega

end SmoothDimensionDrop.SparseCover
