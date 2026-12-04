module

public import SmoothDimensionDrop.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-! Shared vocabulary for the inductive bump construction of Section 3.1. -/

namespace SmoothDimensionDrop.Bumps

open Set
open scoped ContDiff

variable {ι : Type*}

/-- The original system together with `m` copies of `f_v`, perturbed by `b`. -/
def ext (f : ι → ℝ → ℝ) (v : List ι) {m : ℕ} (b : Fin m → ℝ → ℝ) : ι ⊕ Fin m → ℝ → ℝ :=
  Sum.elim f (fun j x => wordMap f v x + b j x)

/-- Admissible perturbations: smooth, vanishing outside `(0,1)`, and of `C¹` size at most `δ`. -/
def Adm {m : ℕ} (δ : ℝ) (b : Fin m → ℝ → ℝ) : Prop :=
  ∀ j, ContDiff ℝ ∞ (b j) ∧ (∀ x, x ∉ Ioo (0 : ℝ) 1 → b j x = 0) ∧ (∀ x, |b j x| ≤ δ) ∧
    ∀ x, |deriv (b j) x| ≤ δ

/-- Admissibility is monotone in the size bound. -/
theorem adm_mono {m : ℕ} {δ δ' : ℝ} {b : Fin m → ℝ → ℝ} (hb : Adm δ b) (h : δ ≤ δ') :
    Adm δ' b :=
  fun j => ⟨(hb j).1, (hb j).2.1, fun x => ((hb j).2.2.1 x).trans h,
    fun x => ((hb j).2.2.2 x).trans h⟩

/-- One step of the construction and its stability below the threshold `δs`. Step: given an
admissible perturbation with room `τ` and two distinct words, a further perturbation of `C^k`
size at most `τ`, supported in a compact set `U ⊆ I` of diameter at most `τ`, makes the two word
maps differ at a point of `K'`, and no nonempty word shorter than `N` maps `U` back into `U`.
Stability: a separation at a point of `K'` and finitely many non-return conditions for a
compact set persist under uniformly small changes of the perturbation. -/
def StepProperty (f : ι → ℝ → ℝ) (v : List ι) (m : ℕ) (K' : Set ℝ) (δs : ℝ) : Prop :=
  (∀ (b : Fin m → ℝ → ℝ) (δ τ : ℝ), Adm δ b → 0 < τ → δ + τ ≤ δs →
    ∀ u w : List (ι ⊕ Fin m), u ≠ w → ∀ N k : ℕ,
      ∃ (b' : Fin m → ℝ → ℝ) (U : Set ℝ) (x : ℝ), Adm (δ + τ) b' ∧
        (∀ j, ∀ i ≤ k, ∀ y, |iteratedDeriv i (fun z => b' j z - b j z) y| ≤ τ) ∧
        (∀ j y, y ∉ U → b' j y = b j y) ∧ IsCompact U ∧ U ⊆ I ∧
        (∀ y ∈ U, ∀ z ∈ U, |y - z| ≤ τ) ∧ x ∈ K' ∧
        wordMap (ext f v b') u x ≠ wordMap (ext f v b') w x ∧
        ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N →
          Disjoint (wordMap (ext f v b') h '' U) U) ∧
  ∀ (b' : Fin m → ℝ → ℝ) (U : Set ℝ) (x : ℝ) (u w : List (ι ⊕ Fin m)) (N : ℕ), Adm δs b' →
    IsCompact U → U ⊆ I → x ∈ K' →
    wordMap (ext f v b') u x ≠ wordMap (ext f v b') w x →
    (∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N → Disjoint (wordMap (ext f v b') h '' U) U) →
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ b'' : Fin m → ℝ → ℝ, Adm δs b'' → (∀ j y, |b'' j y - b' j y| ≤ δ') →
      wordMap (ext f v b'') u x ≠ wordMap (ext f v b'') w x ∧
      ∀ h : List (ι ⊕ Fin m), h ≠ [] → h.length < N →
        Disjoint (wordMap (ext f v b'') h '' U) U

end SmoothDimensionDrop.Bumps
