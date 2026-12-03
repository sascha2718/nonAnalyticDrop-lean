module

public import SmoothDimensionDrop.BlockGeometry

@[expose] public section

/-! # Synchronized recorded blocks and their common prefixes -/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

/-- Concatenate the words of length `N+1` prescribed by a block address. -/
def flatten {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B) (k : ℕ) : A :=
  word (x (k / (N+1))) ⟨k % (N+1),Nat.mod_lt _ (by omega)⟩

def drop {A : Type*} (n : ℕ) (x : ℕ → A) : ℕ → A := fun i => x (i+n)

theorem flatten_first {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B)
    (i : Fin (N+1)) : flatten word x i = word (x 0) i := by
  simp [flatten, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

theorem flatten_drop {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B) :
    drop (N+1) (flatten word x) = flatten word (shift x) := by
  funext i
  simp [drop,flatten,shift,Nat.add_div_right _ (Nat.succ_pos _), Nat.add_mod_right]

theorem flatten_reset {O E B : Type*} {N : ℕ} (word : B → Fin (N+1) → Letter O E)
    (hreset : ∀ b, word b (Fin.last N) = .reset) (x : ℕ → B) (d : ℕ) :
    ∃ k ≤ N, flatten word x (k+d) = .reset := by
  let k := N - d%(N+1)
  have hm : d%(N+1) ≤ N := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have he : k+d = (N+1)*(d/(N+1))+N := by
    dsimp [k]
    have := Nat.div_add_mod d (N+1)
    omega
  have hmod : (k+d)%(N+1) = N := by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨k,Nat.sub_le _ _,?_⟩
  unfold flatten
  convert hreset (x ((k+d)/(N+1))) using 2
  exact Fin.ext hmod

theorem unroll {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b)
    (hb : 0 ≤ b) (hb' : b < 1) (n : ℕ) (ω : ℕ → A) :
    project g ω = prefixValue g n ω (project g (drop n ω)) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    rw [project_rec hg hb hb' ω, ih (shift ω)]
    rfl

theorem prefix_congr {A : Type*} (g : A → ℝ → ℝ) (n : ℕ) {ω τ : ℕ → A}
    (h : ∀ i < n, ω i = τ i) (a : ℝ) : prefixValue g n ω a = prefixValue g n τ a := by
  induction n generalizing ω τ with
  | zero => rfl
  | succ n ih =>
    simp only [prefixValue,h 0 (Nat.succ_pos _)]
    exact congrArg _ (ih (fun i hi => h (i+1) (by omega)))

/-- The map belonging to one complete block. The repetition outside the
specified word is immaterial to its first `N+1` symbols. -/
def blockEval {A B : Type*} {N : ℕ} (g : A → ℝ → ℝ) (word : B → Fin (N+1) → A) (b : B) :
    ℝ → ℝ := prefixValue g (N+1) (flatten word (fun _ => b))

theorem block_rec {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A)
    {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (x : ℕ → B) :
    project g (flatten word x) =
      blockEval g word (x 0) (project g (flatten word (shift x))) := by
  rw [unroll hg hb hb' (N+1), flatten_drop]
  apply prefix_congr
  intro i hi
  exact (flatten_first word x ⟨i,hi⟩).trans (flatten_first word (fun _ => x 0) ⟨i,hi⟩).symm

theorem prefix_lower {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b)
    (c : ℝ≥0) (h : ∀ a, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (c : ℝ≥0∞)*edist x y ≤ edist (g a x) (g a y)) (n : ℕ) (ω : ℕ → A)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (c : ℝ≥0∞)^n * edist x y ≤ edist (prefixValue g n ω x) (prefixValue g n ω y) := by
  induction n generalizing ω with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_right (ih (shift ω)) (c : ℝ≥0∞)).trans
      (h _ _ (prefix_mem hg n (shift ω) hx) _ (prefix_mem hg n (shift ω) hy))

theorem common_blocks_lower {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A)
    {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1)
    (m : B → ℝ≥0) (hm : ∀ B, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (m B : ℝ≥0∞)*edist x y ≤ edist (blockEval g word B x) (blockEval g word B y))
    (j : ℕ) (x y : ℕ → B) (h : ∀ i : Fin j, x i = y i) :
    (∏ i : Fin j, (m (x i) : ℝ≥0∞)) *
      edist (project g (flatten word (drop j x))) (project g (flatten word (drop j y))) ≤
        edist (project g (flatten word x)) (project g (flatten word y)) := by
  induction j generalizing x y with
  | zero =>
    have h0 (v : ℕ → B) : drop 0 v = v := rfl
    simp [h0]
  | succ j ih =>
    have h0 : x 0 = y 0 := h 0
    rw [Fin.prod_univ_succ, mul_assoc, block_rec word hg hb hb' x, block_rec word hg hb hb' y,
      ← h0]
    exact (mul_le_mul_right (ih (shift x) (shift y) (fun i => h i.succ)) _).trans
      (hm _ _ (project_mem hg hb hb' _) _ (project_mem hg hb hb' _))

theorem first_mismatch {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A)
    (hinj : Function.Injective word) (x y : ℕ → B) (hne : x 0 ≠ y 0) :
    ∃ j < N+1, (∀ i < j, flatten word x i = flatten word y i) ∧
      flatten word x j ≠ flatten word y j := by
  classical
  have hex : ∃ i : Fin (N+1), word (x 0) i ≠ word (y 0) i := by
    simpa [funext_iff] using hinj.ne hne
  obtain ⟨i,hi⟩ := hex
  have hi' : flatten word x i ≠ flatten word y i := by simpa [flatten_first] using hi
  let H : ∃ j, flatten word x j ≠ flatten word y j := ⟨i,hi'⟩
  exact ⟨Nat.find H, lt_of_le_of_lt (Nat.find_min' H hi') i.isLt,
    fun k hk => not_not.mp (Nat.find_min H hk), Nat.find_spec H⟩

end SmoothDimensionDrop.BlockGeometry
