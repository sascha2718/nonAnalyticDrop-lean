module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-! A counting bound for sets of times with large gaps. -/

namespace SmoothDimensionDrop.Gaps

/-- A set of times in `{0, …, n - 1}` whose distinct elements are at least `L` apart has
at most `n / L + 1` elements. -/
theorem card_le_of_gap {n L : ℕ} (hL : 0 < L) (T : Finset (Fin n))
    (hT : ∀ k ∈ T, ∀ k' ∈ T, k < k' → (k : ℕ) + L ≤ k') : T.card ≤ n / L + 1 := by
  have key {k k'} (hk : k ∈ T) (hk' : k' ∈ T) (h : k < k') : (k : ℕ) / L < k' / L := by
    have := Nat.div_le_div_right (c := L) (hT k hk k' hk' h)
    rw [Nat.add_div_right _ hL] at this
    omega
  simpa using Finset.card_le_card_of_injOn (fun k : Fin n => (k : ℕ) / L)
    (t := Finset.range (n / L + 1))
    (fun k _ => by simpa using Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le))
    fun k hk k' hk' heq => by
      rcases lt_trichotomy k k' with h | h | h
      exacts [absurd heq (key hk hk' h).ne, h, absurd heq (key hk' hk h).ne']

end SmoothDimensionDrop.Gaps
