module

public import SmoothDimensionDrop.Words

@[expose] public section

/-! Elementary properties of an attractor. -/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

variable {ι : Type*} {f : ι → ℝ → ℝ} {K : Set ℝ}

theorem IsAttractor.nonempty (hK : IsAttractor f K) : K.Nonempty := hK.1

theorem IsAttractor.isCompact (hK : IsAttractor f K) : IsCompact K := hK.2.1

theorem IsAttractor.subset_I (hK : IsAttractor f K) : K ⊆ I := hK.2.2.1

theorem IsAttractor.eq_iUnion (hK : IsAttractor f K) : K = ⋃ i, f i '' K := hK.2.2.2

theorem IsAttractor.wordMap_mem (hK : IsAttractor f K) (w : List ι) {x : ℝ} (hx : x ∈ K) :
    wordMap f w x ∈ K := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    rw [hK.eq_iUnion]
    exact mem_iUnion.2 ⟨i, _, ih, rfl⟩

/-- Every point of `K` belongs to `f_w(K)` for some word of each length. -/
theorem IsAttractor.exists_word (hK : IsAttractor f K) (n : ℕ) {x : ℝ} (hx : x ∈ K) :
    ∃ w : List ι, w.length = n ∧ ∃ y ∈ K, wordMap f w y = x := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, x, hx, rfl⟩
  | succ n ih =>
    rw [hK.eq_iUnion] at hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨w, hw, z, hz, rfl⟩ := ih hy
    exact ⟨i :: w, by simp [hw], z, hz, rfl⟩

end SmoothDimensionDrop
