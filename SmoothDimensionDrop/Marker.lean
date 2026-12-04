module

public import SmoothDimensionDrop.RecordedStage

@[expose] public section

/-! The unchanged affine marker, the initial stage with no active cutoffs, and the
uncountable attractor of `seed` together with the marker. -/

namespace SmoothDimensionDrop.Marker

open Set
open BlockGeometry RecordedStage

/-- The marker `x ↦ r x + 1/6` maps `I` into the gap `(1/12,1/4)`. -/
theorem marker_gap {r : ℝ} (hr : 0 < r) (hr12 : r < 1/12) :
    MapsTo (fun x : ℝ => r*x+1/6) I gap := fun x hx =>
  ⟨show 1/12 < r*x+1/6 by nlinarith [hx.1],show r*x+1/6 < 1/4 by nlinarith [hx.2]⟩

def initial {C : Type*} (r : ℝ) : Model C (Fin 0) r where
  cutoff := Fin.elim0
  translation := fun p => p.1.elim0
  mark := fun _ => none

theorem effective_regular {C : Type*} {r : ℝ} (hr : 0 < r) (hr12 : r < 1/12) :
    ∀ i, RegularBranch 1 ((initial (C := C) r).effective i) := by
  rintro (_|_|⟨i,_⟩)
  exacts [seed_regular,IntervalGeometry.affine_regular (r := r) hr (by linarith) fun x hx =>
    ⟨show 0 ≤ r*x+1/6 by nlinarith [hx.1],show r*x+1/6 ≤ 1 by nlinarith [hx.2]⟩,i.elim0]

/-- Every word in the effective letters occurs in the recorded language of the initial model. -/
theorem initial_occurs {C : Type*} (r : ℝ) {k : ℕ} (w : Fin k → Letter (Fin 0 × C)) :
    RecordedPressure.Occurs (initial (C := C) r).language w := by
  let lift : Letter (Fin 0 × C) → Letter C
    | .old => .old
    | .reset => .reset
    | .tag p => p.1.elim0
  let y (j : ℕ) : Letter (Fin 0 × C) := if hj : j < k then w ⟨j,hj⟩ else .reset
  refine ⟨_,⟨fun n => lift (y n),rfl⟩,fun i => ?_⟩
  change (initial (C := C) r).label _ (lift (y i)) = w i
  rw [show y i = w i by simp [y,i.isLt]]
  cases w i with
  | old => rfl
  | reset => rfl
  | tag p => exact p.1.elim0

theorem initial_valid_of_regular {C : Type*} {r : ℝ} (hr : 0 < r) (hr12 : r < 1/12) :
    ∃ b, (initial (C := C) r).Valid b := by
  let P := initial (C := C) r
  let : Fintype (Fin 0 × C) := Fintype.ofIsEmpty
  have hG := effective_regular (C := C) hr hr12
  obtain ⟨_,b,_,-,hb1,hLip,_⟩ := IntervalGeometry.generator_bounds fun i => (hG i).c1Branch
  have he : Contracts P.effective b := ⟨fun i => (hG i).1,fun i x hx y hy =>
    (IntervalGeometry.lip_bound (hG i).2.1 hx hy).trans
      (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))⟩
  have hraw (i : Letter C) : P.raw i = P.effective (P.label 0 i) := by
    rcases i with _|_|c <;> funext x <;>
      simp [P,initial,Model.raw,Model.effective,branch,Model.label]
  exact ⟨b,hb1,⟨fun i => hraw i ▸ he.maps _,fun i => hraw i ▸ he.bound _⟩,he,
    fun _ _ => .of_forall fun _ => ⟨rfl,fun j => j.elim0⟩⟩

/-- `seed` together with the marker `D x = r x + 1/6` has an attractor whose image under `D`
lies in `I`, is uncountable, and lies in every closed invariant set of `seed` and `D`. The
attractor has no isolated point, since every point is approximated by images of the two
distinct points `D y` and `seed y`. -/
theorem enduring_subsystem {r : ℝ} (hr : 0 < r) (hr12 : r < 1/12) :
    ∃ E ⊆ I, ¬ E.Countable ∧ ∀ S : Set ℝ, IsClosed S → S.Nonempty → S ⊆ I →
      MapsTo seed S S → MapsTo (fun x : ℝ => r*x+1/6) S S → E ⊆ S := by
  let D := fun x : ℝ => r*x+1/6
  have hDI : MapsTo D I I := fun x hx =>
    ⟨show 0 ≤ r*x+1/6 by nlinarith [hx.1],show r*x+1/6 ≤ 1 by nlinarith [hx.2]⟩
  let g : Option Unit → ℝ → ℝ := fun o => o.elim D fun _ => seed
  have hg (o : Option Unit) : RegularBranch 1 (g o) := by
    rcases o with _ | _
    exacts [IntervalGeometry.affine_regular hr (by linarith) hDI,seed_regular]
  obtain ⟨K,hK⟩ := IntervalGeometry.exists_attractor hg
  obtain ⟨-,b,-,hb,hb1,hLip,-⟩ := IntervalGeometry.generator_bounds fun i => (hg i).c1Branch
  have hP : Perfect K := by
    refine ⟨hK.isCompact.isClosed,preperfect_iff_nhds.mpr fun x hx U hU => ?_⟩
    obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hb1
    obtain ⟨w,hw,y,hy,he⟩ := hK.exists_word n hx
    obtain ⟨z,hz,hzy⟩ : ∃ z ∈ K, z ≠ y := by
      by_contra! H
      have h3 : r*y+1/6 = y := H _ (hK.wordMap_mem [none] hy)
      have h4 : 1/3*y+1/3 = y := H _ (hK.wordMap_mem [some ()] hy)
      rw [show y = 1/2 by linarith] at h3
      linarith
    have hd := IntervalGeometry.word_distance hg hLip w (hK.subset_I hz) (hK.subset_I hy)
    have hzy' : |z-y| ≤ 1 := Real.dist_le_of_mem_Icc_01 (hK.subset_I hz) (hK.subset_I hy)
    rw [hw,he] at hd
    refine ⟨wordMap g w z,⟨hεU ?_,hK.wordMap_mem w hz⟩,fun heq => hzy
      (IntervalGeometry.word_injOn hg w (hK.subset_I hz) (hK.subset_I hy) (heq.trans he.symm))⟩
    rw [Metric.mem_ball,Real.dist_eq]
    exact hd.trans_lt (((mul_le_mul_of_nonneg_left hzy' (pow_nonneg hb n)).trans_eq
      (mul_one _)).trans_lt hn)
  have hu : ¬ K.Countable := fun hcount => by
    obtain ⟨f,hf,_,hi⟩ := hP.exists_nat_bool_injection hK.nonempty
    have h : Uncountable (ℕ → Bool) := by
      rw [← Cardinal.aleph0_lt_mk_iff,← Cardinal.power_def,Cardinal.mk_bool,Cardinal.mk_nat,
        Cardinal.two_power_aleph0]
      exact Cardinal.aleph0_lt_continuum
    exact not_countable_univ_iff.mpr h (countable_of_injective_of_countable_image hi.injOn
      (image_univ ▸ hcount.mono hf))
  refine ⟨D '' K,image_subset_iff.mpr fun x hx => hDI (hK.subset_I hx),fun H => hu
    (countable_of_injective_of_countable_image (fun x _ y _ he => by simpa [D,hr.ne'] using he) H),
    fun S hs hS hSI hfS hDS => image_subset_iff.mpr fun x hx => hDS ?_⟩
  refine IntervalGeometry.subset_of_invariant hg hK hs hS hSI ?_ hx
  rintro (_|_)
  exacts [hDS,hfS]

end SmoothDimensionDrop.Marker
