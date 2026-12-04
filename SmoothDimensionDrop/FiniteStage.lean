module

public import SmoothDimensionDrop.IndexedCopies
public import SmoothDimensionDrop.Marker

@[expose] public section

namespace SmoothDimensionDrop.FiniteStage

open Set Filter Topology BlockGeometry RecordedStage RecordedPressure IndexedCopies
open scoped ContDiff

def Negative {C J : Type*} {r : ℝ} [Fintype C] [Fintype J] (P : Model C J r) (t : ℝ) : Prop :=
  ∃ p : ℝ, p < 0 ∧ Tendsto (fun n : ℕ => Real.log (part P.language
    (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p)

/-- The geometric data carried from one finite perturbation to the next.
The number of plateau functions can increase at every round. -/
structure Stage (C : Type*) [Fintype C] (t r : ℝ) where
  J : Type
  [finiteJ : Fintype J]
  model : Model C J r
  valid : ∃ b, model.Valid b
  regular : ∀ i, RegularBranch 1 (model.raw i)
  smooth : ∀ j, ContDiff ℝ ∞ (model.cutoff j)
  compact : ∀ j, HasCompactSupport (model.cutoff j)
  image_raw : ∀ c, MapsTo (model.raw (.tag c)) I gap
  image_effective : ∀ e, MapsTo (model.effective (.tag e)) I gap
  negative : Negative model t

attribute [instance] Stage.finiteJ

variable {C : Type*} [Fintype C] {t r : ℝ}

theorem Stage.raw (S : Stage C t r) : combine (copies S.model) = S.model.raw := by
  funext a; cases a <;> rfl

theorem Stage.smooth_copies (S : Stage C t r) (i : Option C) :
    ContDiff ℝ ∞ (copies S.model i) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => r*x+1/6 := by fun_prop
  cases i
  exacts [h,h.add (ContDiff.sum fun j _ => contDiff_const.mul (S.smooth j))]

theorem Stage.flat (S : Stage C t r) (i : Option C) {x : ℝ} (hx : x ∈ S.model.attractor) :
    derivWithin (copies S.model i) I x = r := by
  classical
  obtain ⟨b,h⟩ := S.valid
  have hxI := (S.model.isAttractor h).subset_I hx
  have haff (d : ℝ) : derivWithin (fun y : ℝ => r*y+d) I x = r :=
    IntervalGeometry.derivWithin_affine hxI
  cases i with
  | none => exact haff (1/6)
  | some c =>
    refine (EventuallyEq.derivWithin_eq_of_nhds ?_).trans (haff (1/6 +
      ∑ j, S.model.translation (j,c) * if S.model.mark x = some j then 1 else 0))
    filter_upwards [h.flat x hx] with y hy
    change _+_+∑ j, S.model.translation (j,c)*S.model.cutoff j y = _
    simp only [hy.2,add_assoc]

/-- Refinement of one finite physical model, before any limiting construction.
At each stage the derivative order, perturbation budget, dimension bound,
and pair of words are independently prescribed. -/
def Refinable (C : Type*) [Fintype C] (t r : ℝ) : Prop :=
  ∀ (S : Stage C t r) (v ε : ℝ) (k : ℕ) (u w : List (Letter C)),
    0 < v → v < t → 0 < ε → ∃ S' : Stage C t r,
      (∀ i l, l ≤ k → ∀ x,
        |iteratedDeriv l (fun y => copies S'.model i y - copies S.model i y) x| ≤ ε) ∧
      ENNReal.ofReal v < dimH S'.model.attractor ∧
      (u ≠ w → ∃ x ∈ S'.model.attractor, wordMap S'.model.raw u x ≠ wordMap S'.model.raw w x)

theorem initial_stage (hr : 0 < r) (hr12 : r < 1/12)
    (hneg : Negative (Marker.initial (C := C) r) t) :
    ∃ S : Stage C t r, ∀ i, copies S.model i = fun x => r*x+1/6 := by
  let P := Marker.initial (C := C) r
  have htag (c : C) : P.raw (.tag c) = fun x => r*x+1/6 := by
    funext x; simp [P,Model.raw,Marker.initial]
  have hreset := Marker.effective_regular (C := C) hr hr12 .reset
  have hraw : ∀ i, RegularBranch 1 (P.raw i) := by
    rintro (_|_|c)
    exacts [seed_regular,hreset,htag c ▸ hreset]
  refine ⟨⟨Fin 0,P,Marker.initial_valid_of_regular hr hr12,hraw,(·.elim0),(·.elim0),
    fun c => (htag c).symm ▸ Marker.marker_gap hr hr12,fun e => e.1.elim0,hneg⟩,?_⟩
  rintro (_|c)
  exacts [rfl,htag c]

end SmoothDimensionDrop.FiniteStage
