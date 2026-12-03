module

public import SmoothDimensionDrop.Defs

@[expose] public section

/-! Reindexing a system `F : κ → ℝ → ℝ` along an equivalence `e : κ' ≃ κ` preserves its
word maps up to relabelling, its attractors, its exact overlaps and its pressure. -/

namespace SmoothDimensionDrop.Reindex

variable {κ κ' : Type*} (F : κ → ℝ → ℝ) (e : κ' ≃ κ)

/-- The word maps of a reindexed system are the word maps of the relabelled words. -/
theorem wordMap_comp_equiv (w : List κ') : wordMap (F ∘ e) w = wordMap F (w.map e) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (F ∘ e) i ∘ wordMap (F ∘ e) w = F (e i) ∘ wordMap F (w.map e)
    rw [ih]; rfl

/-- Reindexing a system along an equivalence does not change its attractors. -/
theorem isAttractor_comp_equiv_iff {K : Set ℝ} : IsAttractor (F ∘ e) K ↔ IsAttractor F K := by
  have h : (⋃ i, (F ∘ e) i '' K) = ⋃ j, F j '' K :=
    e.surjective.iUnion_comp (fun j => F j '' K)
  unfold IsAttractor
  rw [h]

/-- Reindexing a system along an equivalence does not change its exact overlaps. -/
theorem hasExactOverlap_comp_equiv_iff {K : Set ℝ} :
    HasExactOverlap (F ∘ e) K ↔ HasExactOverlap F K := by
  constructor
  · rintro ⟨u, v, huv, h⟩
    refine ⟨u.map e, v.map e, fun h' => huv (List.map_injective_iff.mpr e.injective h'), ?_⟩
    simpa only [wordMap_comp_equiv] using h
  · rintro ⟨u, v, huv, h⟩
    refine ⟨u.map e.symm, v.map e.symm,
      fun h' => huv (List.map_injective_iff.mpr e.symm.injective h'), ?_⟩
    simpa only [wordMap_comp_equiv, List.map_map, Equiv.self_comp_symm, List.map_id] using h

/-- The partition sums of a reindexed system agree with those of the original system. -/
theorem partition_comp_equiv [Fintype κ] [Fintype κ'] (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → κ', intervalLip (wordMap (F ∘ e) (List.ofFn w)) ^ t) =
      ∑ w : Fin n → κ, intervalLip (wordMap F (List.ofFn w)) ^ t := by
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun w => ?_
  rw [wordMap_comp_equiv, List.map_ofFn]
  rfl

/-- Reindexing a system along an equivalence does not change its pressure. -/
theorem intervalPressure_comp_equiv_iff [Fintype κ] [Fintype κ'] {t p : ℝ} :
    IntervalPressure (F ∘ e) t p ↔ IntervalPressure F t p := by
  simp only [IntervalPressure, partition_comp_equiv]

end SmoothDimensionDrop.Reindex
