module

public import SmoothDimensionDrop.IndexedCopies
public import SmoothDimensionDrop.Marker
public import SmoothDimensionDrop.RecordedCovers

@[expose] public section

namespace SmoothDimensionDrop.FiniteStage

open Set Filter Topology Metric BlockGeometry RecordedStage RecordedPressure IndexedCopies
open scoped ContDiff ENNReal

def Negative {O C J : Type*} [Fintype O] [Fintype C] [Fintype J] (P : Model O C J) (t : ℝ) : Prop :=
  ∃ p : ℝ, p < 0 ∧ Tendsto (fun n : ℕ => Real.log (part P.language
    (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p)

/-- The geometric data carried from one finite perturbation to the next.
The number of plateau functions can increase at every round. -/
structure Stage {O C : Type*} [Fintype O] [Fintype C] (F : O → ℝ → ℝ) (α t r a R : ℝ) where
  J : Type
  [finiteJ : Fintype J]
  model : Model O C J
  original_eq : model.original = F
  ratio_eq : model.ratio = r
  offset_eq : model.offset = a
  valid : ∃ b, model.Valid b
  regular : ∀ i, RegularBranch α (model.raw i)
  smooth : ∀ j, ContDiff ℝ ∞ (model.cutoff j)
  compact : ∀ j, HasCompactSupport (model.cutoff j)
  image_raw : ∀ c, MapsTo (model.raw (.tag c)) I (ball a R)
  image_effective : ∀ e, MapsTo (model.effective (.tag e)) I (ball a R)
  negative : Negative model t

attribute [instance] Stage.finiteJ

variable {O C : Type*} [Fintype O] [Fintype C] {F : O → ℝ → ℝ} {α t r a R : ℝ}

theorem Stage.raw (S : Stage (C := C) F α t r a R) :
    combine F (copies S.model) = S.model.raw := (congrArg (fun f => combine f (copies S.model)) S.original_eq.symm).trans (raw_eq S.model)

theorem Stage.smooth_copies (S : Stage (C := C) F α t r a R) (i : Option C) :
    ContDiff ℝ ∞ (copies S.model i) := by
  cases i with
  | none => change ContDiff ℝ ∞ (fun x : ℝ => S.model.ratio*x+S.model.offset); fun_prop
  | some c =>
    apply ContDiff.add (f := fun x : ℝ => S.model.ratio*x+S.model.offset) (by fun_prop)
    exact ContDiff.sum fun j _ => contDiff_const.mul (S.smooth j)

theorem Stage.maps (S : Stage (C := C) F α t r a R) (i : Option C) :
    MapsTo (copies S.model i) I I := by
  cases i with
  | none => exact (S.regular .reset).1
  | some c => exact (S.regular (.tag c)).1

theorem Stage.flat (S : Stage (C := C) F α t r a R) (i : Option C)
    {x : ℝ} (hx : x ∈ S.model.attractor) : derivWithin (copies S.model i) I x = r := by
  classical
  obtain ⟨b,h⟩ := S.valid
  have hxI := (S.model.isAttractor h).subset_I hx
  have haff (d : ℝ) : derivWithin (fun y : ℝ => S.model.ratio*y+d) I x = r := by
    apply Eq.trans _ S.ratio_eq
    simpa using (((hasDerivAt_id x).const_mul S.model.ratio).add_const d).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) x hxI)
  cases i with
  | none => exact haff S.model.offset
  | some c =>
    let z := ∑ j, S.model.translation (j,c) * (if S.model.mark x = some j then 1 else 0)
    have he : copies S.model (some c) =ᶠ[𝓝 x] fun y => S.model.ratio*y+(S.model.offset+z) := by
      filter_upwards [h.flat x hx] with y hy
      change _+_+∑ j, S.model.translation (j,c)*S.model.cutoff j y = _
      simp only [hy.2,add_assoc,z]
    exact he.derivWithin_eq_of_nhds.trans (haff _)

theorem Stage.effective_regular (S : Stage (C := C) F α t r a R) (hf : ∀ i, RegularBranch α (F i))
    (hr : 0 < r) (hr1 : r < 1) (i : Letter O (S.J×C)) : RegularBranch α (S.model.effective i) := by
  obtain ⟨b,h⟩ := S.valid
  cases i with
  | old j => change RegularBranch α (S.model.original j); rw [S.original_eq]; exact hf j
  | reset =>
    apply Marker.affine_regular (S.ratio_eq.symm ▸ hr) (S.ratio_eq.symm ▸ hr1)
    exact h.recorded_contracts.maps .reset
  | tag e =>
    have hl : S.model.effective (.tag e) = fun x => S.model.ratio*x+(S.model.offset+S.model.translation e) := by
      funext x; simp [Model.effective,branch,add_assoc]
    rw [hl]
    exact Marker.affine_regular (S.ratio_eq.symm ▸ hr) (S.ratio_eq.symm ▸ hr1)
      (hl ▸ h.recorded_contracts.maps (.tag e))

/-- Refinement of one finite physical model, before any limiting construction.
At each stage the derivative order, perturbation budget, dimension bound,
and pair of words are independently prescribed. -/
def Refinable (F : O → ℝ → ℝ) (α t r a R : ℝ) : Prop :=
  ∀ (S : Stage (C := C) F α t r a R) (v ε : ℝ) (k : ℕ) (u w : List (Letter O C)),
    0 < v → v < t → 0 < ε → ∃ S' : Stage (C := C) F α t r a R,
      (∀ i l, l ≤ k → ∀ x, |iteratedDeriv l (fun y => copies S'.model i y - copies S.model i y) x| ≤ ε) ∧
      ENNReal.ofReal v < dimH S'.model.attractor ∧
      (u ≠ w → ∃ x ∈ S'.model.attractor, wordMap S'.model.raw u x ≠ wordMap S'.model.raw w x)

theorem initial_stage [Nonempty O] (hf : ∀ i, RegularBranch α (F i)) (hr : 0 < r)
    (hr1 : r < 1) (hm : MapsTo (fun x : ℝ => r*x+a) I I)
    (hgap : MapsTo (fun x : ℝ => r*x+a) I (ball a R))
    (hneg : Negative (Marker.initial (C := C) F r a) t) :
    ∃ S : Stage (C := C) F α t r a R, ∀ i, copies S.model i = fun x => r*x+a := by
  let P := Marker.initial (C := C) F r a
  have htag (c : C) : P.raw (.tag c) = fun x => r*x+a := by funext x; simp [P,Model.raw,Marker.initial]
  have hraw : ∀ i, RegularBranch α (P.raw i) := by
    rintro (j|_|c)
    · exact hf j
    · exact Marker.affine_regular hr hr1 hm
    · rw [htag]; exact Marker.affine_regular hr hr1 hm
  let S : Stage (C := C) F α t r a R := ⟨Fin 0,P,rfl,rfl,rfl,
    Marker.initial_valid_of_regular hf hr hr1 hm,hraw,(fun j => j.elim0),(fun j => j.elim0),
    fun c => (htag c).symm ▸ hgap,
    fun e => e.1.elim0,hneg⟩
  refine ⟨S,?_⟩
  rintro (_|j)
  · rfl
  · funext x; simp [S,P,copies,Model.raw,Marker.initial]

end SmoothDimensionDrop.FiniteStage
