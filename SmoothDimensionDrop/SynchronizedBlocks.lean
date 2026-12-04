module

public import SmoothDimensionDrop.BlockGeometry

@[expose] public section

/-! # Synchronized recorded blocks and their common prefixes -/

namespace SmoothDimensionDrop.BlockGeometry

open Set
open scoped ENNReal NNReal

/-- Concatenate the words of length `N+1` prescribed by a block address. -/
def flatten {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B) (k : ℕ) : A :=
  word (x (k / (N+1))) ⟨k % (N+1),Nat.mod_lt _ (by omega)⟩

theorem flatten_first {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B)
    (i : Fin (N+1)) : flatten word x i = word (x 0) i := by
  simp [flatten, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

theorem flatten_inside {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B)
    (q : ℕ) (i : Fin (N+1)) : flatten word x (i+q*(N+1)) = word (x q) i := by
  simp [flatten, Nat.add_mul_div_right _ _ (Nat.succ_pos N), Nat.div_eq_of_lt i.isLt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- The map belonging to one complete block, the first letter outermost. -/
def blockEval {A B : Type*} {N : ℕ} (g : A → ℝ → ℝ) (word : B → Fin (N+1) → A) (b : B) :
    ℝ → ℝ := (List.ofFn (word b)).foldr (fun a h => g a ∘ h) id

/-- Restoring a common prefix of `n` symbols multiplies distances of codes at least by the
lower contraction bounds of these symbols. -/
theorem restore_prefix {A : Type*} (π : (ℕ → A) → ℝ) (G : A → ℝ → ℝ) (c : A → ℝ≥0)
    (hπ : ∀ X, π X ∈ Icc (0:ℝ) 1) (hrec : ∀ X, π X = G (X 0) (π (shift X)))
    (hc : ∀ a, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (c a : ℝ≥0∞) * edist x y ≤ edist (G a x) (G a y))
    (n : ℕ) (X Y : ℕ → A) (h : ∀ i : Fin n, X i = Y i) :
    (∏ i : Fin n, (c (X i) : ℝ≥0∞)) * edist (π (drop n X)) (π (drop n Y)) ≤ edist (π X) (π Y) := by
  induction n generalizing X Y with
  | zero => exact (one_mul _).le
  | succ n ih =>
    have h0 : X 0 = Y 0 := h 0
    rw [Fin.prod_univ_succ, mul_assoc, hrec X, hrec Y, ← h0]
    exact (mul_le_mul_right (ih (shift X) (shift Y) fun i => h i.succ) _).trans
      (hc _ _ (hπ _) _ (hπ _))

end SmoothDimensionDrop.BlockGeometry
