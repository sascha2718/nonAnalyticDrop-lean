module

public import SmoothDimensionDrop.Words
public import SmoothDimensionDrop.Bump
public import SmoothDimensionDrop.Attractor
public import SmoothDimensionDrop.Vocab

@[expose] public section

/-! A counting bound for sets of times with large gaps. -/

namespace SmoothDimensionDrop.Gaps

/-- A set of times in `{0, …, n - 1}` whose distinct elements are at least `L` apart has
at most `n / L + 1` elements. -/
theorem card_le_of_gap {n L : ℕ} (hL : 0 < L) (T : Finset (Fin n))
    (hT : ∀ k ∈ T, ∀ k' ∈ T, k < k' → (k : ℕ) + L ≤ k') : T.card ≤ n / L + 1 := by
  have hmaps : Set.MapsTo (fun k : Fin n => (k : ℕ) / L) (T : Set (Fin n))
      (Finset.range (n / L + 1) : Set ℕ) := by
    intro k _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le)
  have key : ∀ k ∈ T, ∀ k' ∈ T, k < k' → (k : ℕ) / L ≠ (k' : ℕ) / L := by
    intro k hk k' hk' hlt heq
    have h1 := hT k hk k' hk' hlt
    have h2 := Nat.div_mul_le_self (k : ℕ) L
    have h3 := Nat.lt_div_mul_add (a := (k' : ℕ)) hL
    rw [← heq] at h3
    omega
  have hinj : Set.InjOn (fun k : Fin n => (k : ℕ) / L) (T : Set (Fin n)) := by
    intro k hk k' hk' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k hk k' hk' h heq
    · exact key k' hk' k hk h heq.symm
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

end SmoothDimensionDrop.Gaps
