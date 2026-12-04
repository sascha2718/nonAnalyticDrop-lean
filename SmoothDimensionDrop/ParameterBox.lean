module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-! # A uniform radius for locally constant observations on a compact set -/

namespace SmoothDimensionDrop.BlockGeometry

open Topology Set

/-- A compact set of points with locally constant observations has one
uniform radius protecting every observation, including at nearby points. -/
theorem uniform_flatness {Y : Type*} {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → Y) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F y = F x) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → ∀ᶠ t in 𝓝 y, F t = F x := by
  obtain ⟨δ,hδ,H⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x : K => {y | ∀ᶠ t in 𝓝 y, F t = F x}) (fun _ => isOpen_setOfPred_eventually_nhds)
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,h x hx⟩
  refine ⟨δ,hδ,fun x hx y hy => ?_⟩
  obtain ⟨v,hv⟩ := H x hx
  have hx' : F x = F v := (hv (Metric.mem_ball_self hδ)).self_of_nhds
  exact (hv hy).mono fun t ht => ht.trans hx'.symm

end SmoothDimensionDrop.BlockGeometry
