module

public import SmoothDimensionDrop.IntervalGeometry
public import SmoothDimensionDrop.Normalization

@[expose] public section

namespace SmoothDimensionDrop.ConformalPressure

open Set Filter Topology
open IntervalGeometry

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ}

/-- A derivative within the closed interval is bounded by the secant Lipschitz constant,
also at the endpoints by continuity. -/
theorem derivative_le_lip {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I)
    {x : ℝ} (hx : x ∈ I) : |derivWithin g I x| ≤ intervalLip g := by
  have h₀ : 0 ≤ intervalLip g := by
    have h := lip_bound hg (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    simp at h
    exact (abs_nonneg _).trans h
  have hcl : closure (Ioo (0 : ℝ) 1) = I := closure_Ioo zero_ne_one
  have hi (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : |derivWithin g I y| ≤ intervalLip g := by
    have hmem : I ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    rw [derivWithin_of_mem_nhds hmem, ← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' h₀
    filter_upwards [hmem] with z hz
    simpa only [Real.norm_eq_abs] using lip_bound hg hz (Ioo_subset_Icc_self hy)
  apply le_on_closure hi _ continuousOn_const (hcl ▸ hx)
  rw [hcl]
  exact (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs

/-- A positive bounded transfer eigenfunction on the attractor determines the pressure
computed from Lipschitz constants on all of I. -/
theorem of_transfer {K : Set ℝ} (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {q lam : ℝ} (hq : 0 ≤ q) (hlam : 0 < lam)
    {h : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ x ∈ K, a ≤ h x ∧ h x ≤ b)
    (he : ∀ x ∈ K, (∑ i, |derivWithin (f i) I x| ^ q * h (f i x)) = lam * h x) :
    IntervalPressure f q (Real.log lam) := by
  obtain ⟨x,hx⟩ := hK.nonempty
  obtain ⟨D,hD,hcomp⟩ := bounded_distortion hα hf
  let d := fun i => derivWithin (f i) I
  have hder (w : List ι) :
      derivWithin (wordMap f w) I x = Normalization.wordDerivative f d w x :=
    (Normalization.hasDerivWithinAt_word (fun i => (hf i).1)
      (fun i z hz => ((hf i).2.1.differentiableOn one_ne_zero z hz).hasDerivWithinAt)
      w (hK.subset_I hx)).derivWithin ((uniqueDiffOn_Icc zero_lt_one) x (hK.subset_I hx))
  have hmaps (i : ι) : MapsTo (f i) K K := fun z hz => hK.wordMap_mem [i] hz
  apply Normalization.pressure_of_transfer (d := d) hx hmaps he hlam ha hb
    (zero_lt_one.trans_le hD) hq hbound (fun w => intervalLip (wordMap f w))
  intro w
  rw [← hder]
  refine ⟨derivative_le_lip (word_contDiffOn hf w) (hK.subset_I hx), ?_⟩
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨y,hy,z,hz,hyz,rfl⟩
    obtain ⟨p,hp,heq⟩ := secant (word_contDiffOn hf w) hy hz
    rw [heq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hyz))]
    exact hcomp w p hp x (hK.subset_I hx)

end SmoothDimensionDrop.ConformalPressure
