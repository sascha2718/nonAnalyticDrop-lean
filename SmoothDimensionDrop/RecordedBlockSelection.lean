module

public import SmoothDimensionDrop.SynchronizedBlocks

@[expose] public section

/-! # Synchronized blocks of a recording with finite lookahead -/

namespace SmoothDimensionDrop.BlockGeometry


/-- Record the observable on every successive tail of a raw address. -/
def recordStream {A S : Type*} (rec : (ℕ → A) → S) (x : ℕ → A) (i : ℕ) : S :=
  rec (drop i x)

/-- A finite-lookahead recording with an unchanged reset produces distinct,
freely concatenable effective blocks of common length `n+2*k+1`. -/
theorem synchronized_family {A S B : Type*} (rec : (ℕ → A) → S) (reset : A) (d : S)
    (k n : ℕ) (hlook : ∀ x y, (∀ j ≤ k, x j = y j) → rec x = rec y)
    (hreset : ∀ x, x 0 = reset → rec x = d) (v : B → Fin n → S) (hv : Function.Injective v)
    (rep : B → ℕ → A) (hrep : ∀ b (i : Fin n), recordStream rec (rep b) i = v b i) :
    ∃ (raw : B → Fin (n+2*k+1) → A) (word : B → Fin (n+2*k+1) → S),
      Function.Injective word ∧ (∀ b (i : Fin n), word b ⟨i,by omega⟩ = v b i) ∧
      ∀ x : ℕ → B, recordStream rec (flatten raw x) = flatten word x := by
  let T := n+2*k+1
  let r (b : B) (i : ℕ) := if i < n+k then rep b i else reset
  let raw (b : B) (i : Fin T) := r b i
  let word (b : B) (i : Fin T) := rec (drop i (r b))
  have hfirst (b : B) (i : Fin n) : word b ⟨i,by dsimp [T]; omega⟩ = v b i := by
    rw [← hrep b i]
    apply hlook
    intro j hj
    simp [r, drop, show j+(i : ℕ)<n+k by omega]
  refine ⟨raw,word,?_,hfirst,?_⟩
  · intro b b' heq
    apply hv
    funext i
    rw [← hfirst b i, ← hfirst b' i, heq]
  · intro x
    funext p
    let q := p/T
    let m := p%T
    have hT : 0<T := Nat.succ_pos _
    have hm : m<T := Nat.mod_lt _ hT
    have hp : p=m+q*T := by simpa [m,q,Nat.mul_comm] using (Nat.mod_add_div p T).symm
    have hval (j : ℕ) (hj : m+j<T) : flatten raw x (j+p) = r (x q) (j+m) := by
      have he : j+p = (j+m)+q*T := by omega
      rw [he]
      exact flatten_inside raw x q ⟨j+m,by omega⟩
    change rec (drop p (flatten raw x)) = rec (drop m (r (x q)))
    by_cases hh : m < n+k
    · apply hlook
      intro j hj
      exact hval j (by dsimp [T] at *; omega)
    · have hx : drop p (flatten raw x) 0 = reset := by
        change flatten raw x (0+p) = reset
        rw [hval 0 (by omega)]
        simp [r,hh]
      have hy : drop m (r (x q)) 0 = reset := by
        simp [drop,r,hh]
      rw [hreset _ hx,hreset _ hy]

end SmoothDimensionDrop.BlockGeometry
