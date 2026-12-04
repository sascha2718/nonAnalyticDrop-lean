module

public import SmoothDimensionDrop.BlockGeometry

@[expose] public section

/-! # Separation of the original branch from the gap branches -/

namespace SmoothDimensionDrop.BlockGeometry

open Set MeasureTheory
open scoped ENNReal

/-- Integrated over the product of the translation intervals, the energy of two codes with
different first letters is uniformly bounded. Two gap branches are handled by
`tagged_box_energy`. The original branch maps `[0,1]` into `[1/3,2/3]`, at distance at least
`1/12` from the images of the gap branches. -/
theorem first_symbol_energy {E : Type*} [Fintype E] (Q : E → Set ℝ)
    (hQ : ∀ i, Bornology.IsBounded (Q i)) {r b u : ℝ}
    (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch r (fun i => z i)) b)
    (hgm : ∀ a, Measurable fun p : (∀ i, Q i) × Icc (0:ℝ) 1 => branch r (fun i => p.1 i) a p.2)
    (hj : ∀ (z : ∀ i, Q i) a, a ≠ .old → MapsTo (branch r (fun i => z i) a) (Icc 0 1) gap) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ ω τ : ℕ → Letter E, ω 0 ≠ τ 0 →
      (∫⁻ z, edist (project (branch r (fun i => z i)) ω)
        (project (branch r (fun i => z i)) τ) ^ (-u)
        ∂Measure.pi (fun i => sliceMeasure (Q i))) ≤ C := by
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  obtain ⟨C, hC, htag⟩ := tagged_box_energy Q hQ hr hr3 hb hb' hu' hg hgm
  let g (z : ∀ i, Q i) := branch r (fun i => z i)
  have hfar (z : ∀ i, Q i) (ω τ : ℕ → Letter E) (hω : ω 0 = .old) (hτ : τ 0 ≠ .old) :
      ENNReal.ofReal (1/12) ≤ edist (project (g z) ω) (project (g z) τ) := by
    have h1 := project_mem (hg z) hb hb' (shift ω)
    have h2 := hj z _ hτ (project_mem (hg z) hb hb' (shift τ))
    rw [project_rec (hg z) hb hb' ω, project_rec (hg z) hb hb' τ, edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (le_abs.mpr (Or.inl ?_))
    simp only [hω, branch, seed] at h2 ⊢
    linarith [h1.1, h2.2]
  refine ⟨ENNReal.ofReal (1/12) ^ (-u) * Measure.pi (fun i => sliceMeasure (Q i)) univ + C,
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero (by norm_num)
    ENNReal.ofReal_ne_top).lt_top (measure_lt_top _ _), hC⟩, fun ω τ hne => ?_⟩
  by_cases hold : ω 0 = .old ∨ τ 0 = .old
  · refine le_add_right ((lintegral_mono fun z => ?_).trans_eq (lintegral_const _))
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow ?_ hu)
    rcases hold with h | h
    · exact hfar z ω τ h (h ▸ hne.symm)
    · exact edist_comm (project (g z) τ) _ ▸ hfar z τ ω h (h ▸ hne)
  refine le_add_left ?_
  cases h1 : ω 0 <;> cases h2 : τ 0 <;> simp_all only [reduceCtorEq, Letter.tag.injEq, ne_eq,
    true_or, or_true, or_false, not_true_eq_false, not_false_eq_true]
  · simpa only [edist_comm] using htag _ τ ω h2 (Or.inl h1)
  · exact htag _ ω τ h1 (Or.inr ⟨_,Ne.symm hne,h2⟩)

end SmoothDimensionDrop.BlockGeometry
