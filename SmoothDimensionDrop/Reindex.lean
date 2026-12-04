module

public import SmoothDimensionDrop.Defs

@[expose] public section

/-! Reindexing a system `F : κ → ℝ → ℝ` along an equivalence `e : κ' ≃ κ` relabels its word
maps and keeps its attractors and pressure zero. An exact overlap of the reindexed system is
one of `F`. -/

namespace SmoothDimensionDrop.Reindex

variable {κ κ' : Type*} (F : κ → ℝ → ℝ) (e : κ' ≃ κ)

/-- The word maps of a reindexed system are the word maps of the relabelled words. -/
theorem wordMap_comp_equiv (w : List κ') : wordMap (F ∘ e) w = wordMap F (w.map e) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (F ∘ e) i ∘ wordMap (F ∘ e) w = F (e i) ∘ wordMap F (w.map e)
    rw [ih]; rfl

/-- An attractor of a system is an attractor of the reindexed system. -/
theorem isAttractor_comp_equiv {K : Set ℝ} (hK : IsAttractor F K) : IsAttractor (F ∘ e) K :=
  ⟨hK.1,hK.2.1,hK.2.2.1,hK.2.2.2.trans (e.surjective.iUnion_comp fun j => F j '' K).symm⟩

/-- An exact overlap of the reindexed system is an exact overlap of the system. -/
theorem hasExactOverlap_of_comp_equiv {K : Set ℝ} (h : HasExactOverlap (F ∘ e) K) :
    HasExactOverlap F K := by
  obtain ⟨u, v, huv, h⟩ := h
  refine ⟨u.map e, v.map e, fun h' => huv (List.map_injective_iff.mpr e.injective h'), ?_⟩
  simpa only [wordMap_comp_equiv] using h

/-- Reindexing a system along an equivalence keeps the pressure zero at `t`. -/
theorem intervalPressure_comp_equiv [Fintype κ] [Fintype κ'] {t : ℝ}
    (h : IntervalPressure F t 0) : IntervalPressure (F ∘ e) t 0 := by
  refine Filter.Tendsto.congr (fun n => ?_) h
  congr 2
  exact (Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun w => by
    rw [wordMap_comp_equiv, List.map_ofFn]; rfl).symm

end SmoothDimensionDrop.Reindex
