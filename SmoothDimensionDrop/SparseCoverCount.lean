module

public import SmoothDimensionDrop.Gaps
public import SmoothDimensionDrop.Words
public import Mathlib.Algebra.Order.Ring.GeomSum

@[expose] public section

/-! Return times in Lemma 3.1: a coding of length `n L` whose orbit avoids the sets `U j`,
`j ≥ n`, and whose letters `inr` are applied on `⋃ U j` has at most `2 n` letters `inr`. -/

namespace SmoothDimensionDrop.SparseCover

open Set

variable {ι κ : Type*}

/-- Counting the letters `inr`. Each letter `inr` of the coding is applied at a point of some
`U j` with `j < n`. By the non-return condition, distinct visits of the orbit to `U j` are at
least `2^(j+1) L` steps apart, so there are at most `n / 2^(j+1) + 1` of them. -/
theorem countP_isRight_le {F : ι ⊕ κ → ℝ → ℝ} {U : ℕ → Set ℝ} {L n : ℕ} (hL : 0 < L)
    (hret : ∀ j (h : List (ι ⊕ κ)), h ≠ [] → h.length < 2 ^ (j + 1) * L →
      Disjoint (wordMap F h '' U j) (U j))
    {w : List (ι ⊕ κ)} (hw : w.length = n * L) {y : ℝ}
    (hadm : ∀ i (hi : i < w.length), w[i].isRight → wordMap F (w.drop (i + 1)) y ∈ ⋃ j, U j)
    (hB : ∀ k ≤ w.length, ∀ j, n ≤ j → wordMap F (w.drop k) y ∉ U j) :
    w.countP (fun a => a.isRight) ≤ 2 * n := by
  classical
  let T : ℕ → Finset (Fin w.length) := fun j =>
    Finset.univ.filter fun i => wordMap F (w.drop ((i : ℕ) + 1)) y ∈ U j
  have hsub : (Finset.univ.filter fun i : Fin w.length => w[(i : ℕ)].isRight = true) ⊆
      (Finset.range n).biUnion T := by
    intro i hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hadm i i.2 (Finset.mem_filter.1 hi).2)
    exact Finset.mem_biUnion.2
      ⟨j, Finset.mem_range.2 (not_le.1 fun h => hB _ i.2 j h hj), by simp [T, hj]⟩
  have hT (j : ℕ) : (T j).card ≤ n / 2 ^ (j + 1) + 1 := by
    refine (Gaps.card_le_of_gap (L := 2 ^ (j + 1) * L) (by positivity) (T j) ?_).trans_eq
      (by rw [hw, Nat.mul_div_mul_right _ _ hL])
    intro k hk k' hk' hkk'
    simp [T] at hk hk'
    by_contra hgap
    have hd := hret j ((w.drop (k + 1)).take (k' - k))
      (List.ne_nil_of_length_pos (by simp; omega)) (by simp; omega)
    rw [← List.take_append_drop (k' - k) (w.drop (k + 1)), List.drop_drop,
      show (k : ℕ) + 1 + (k' - k) = k' + 1 by omega, wordMap_append] at hk
    exact disjoint_left.mp hd ⟨_, hk', rfl⟩ hk
  calc w.countP (fun a => a.isRight)
      = (Finset.univ.filter fun i : Fin w.length => w[(i : ℕ)].isRight = true).card := by
        conv_lhs => rw [← List.ofFn_getElem (xs := w)]
        rw [List.ofFn_eq_map, List.countP_map, ← List.toFinset_finRange,
          List.Nodup.card_eq_countP (List.nodup_finRange _)]
        rfl
    _ ≤ ((Finset.range n).biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range n, (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range n, (n / 2 ^ (j + 1) + 1) := Finset.sum_le_sum fun j _ => hT j
    _ ≤ 2 * n := by
      have h := Nat.geom_sum_Ico_le le_rfl n (n + 1)
      rw [Finset.sum_Ico_eq_sum_range] at h
      simp [Finset.sum_add_distrib, add_comm] at h ⊢
      omega

end SmoothDimensionDrop.SparseCover
