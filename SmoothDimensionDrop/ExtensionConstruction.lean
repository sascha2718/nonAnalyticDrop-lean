module

public import SmoothDimensionDrop.DiagonalExtension
public import SmoothDimensionDrop.FinitePerturbation

@[expose] public section

namespace SmoothDimensionDrop.ExtensionConstruction

open Set Filter Topology Metric
open FiniteStage
open scoped ENNReal ContDiff

/-- Successive finite perturbations of the repeated gap map in the coordinates
where the original derivative weights sum to ρ. -/
theorem exists_normalized_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    {α t T : ℝ} (F : ι → ℝ → ℝ) (K₀ : Set ℝ) (ρ η : ℝ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t) (htT : t < T) (ht₁ : t < 1)
    (_hρ : 0 < ρ) (hρ₁ : ρ < 1) (hη : 0 < η) (hF : ∀ i, RegularBranch α (F i))
    (hosc : OpenSetCondition F) (hK : IsAttractor F K₀) (hd : dimH K₀ < ENNReal.ofReal t)
    (_hsum : ∀ x ∈ I, (∑ i, |derivWithin (F i) I x|^T) = ρ) :
    NormalizedLimit.NormalizedExtension F α t T ρ η := by
  let δ := η/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨V,a,R,M,r,hVopen,hVI,hVK,hVmap,hVdis,hR,hball,hM,hr,hr3,hrδ,hrR,hfloor,
    hweight,hgrow,hmap,hnegative⟩ := Marker.choose_parameters hα ht htT ht₁ hρ₁ hδ hF hosc hK hd
  let C := Fin (M-1)
  let : Nonempty C := ⟨⟨0,by omega⟩⟩
  have hcard : Fintype.card (Option C) = M := by simp [C]; omega
  have hcount : (Fintype.card C : ℝ)+2 = (M:ℝ)+1 := by
    exact_mod_cast (show Fintype.card C+2 = M+1 by simp [C]; omega)
  have hgrowth : 1 < ((Fintype.card C:ℝ)+2)*r^t := hcount.symm ▸ hgrow
  have hctr : r < 1 := by linarith
  have haV : a ∈ V := (hball (mem_closedBall_self hR.le)).1
  obtain ⟨p,-,hap⟩ := mem_thickening_iff.mp (hVK haV)
  rw [Real.dist_eq] at hap
  have hrawI (x : ℝ) (hx : x ∈ I) := Ioo_subset_Icc_self
    (hVI (hball (closedBall_subset_closedBall hrR.le (hmap hx))).1)
  obtain ⟨start,hstart⟩ := initial_stage (C := C) hF hr hctr hrawI
    (fun x hx => closedBall_subset_ball hrR (hmap hx)) hnegative
  let D : FinitePerturbation.Geometry F r a R := ⟨V,hVI,hVmap,hVdis,hball,hmap,hrR⟩
  have href : Refinable (C := C) F α t r a R :=
    D.refinable hα hα₁ ht ht₁ hr hr3 hF (fun i x hx => (hfloor i x hx).le) hgrowth
  apply DiagonalExtension.of_refinement (p := p) (γ := r/8) hα hα₁ ht hr hctr hF
    (by simpa only [hcard] using hweight) (by positivity) (by linarith) (by linarith)
    (by dsimp [δ] at hap hrδ; linarith) start hstart href

end SmoothDimensionDrop.ExtensionConstruction
