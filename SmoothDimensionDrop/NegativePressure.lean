module

public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.StageStability

@[expose] public section

/-! # Persistence of a strictly negative recorded pressure -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Set Filter Topology BlockGeometry

variable {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
variable (P : Model C J r)

/-- Negativity of the pressure at a frozen finite stage persists for all coefficients with
the same recording, since translations do not change the Lipschitz constants of word maps. -/
theorem negative_near {t : ℝ} (hN : FiniteStage.Negative P t)
    (hstable : ∀ᶠ z in 𝓝 P.translation, (P.withCoefficients z).address = P.address) :
    ∀ᶠ z in 𝓝 P.translation, FiniteStage.Negative (P.withCoefficients z) t :=
  hstable.mono fun z hz => by
    simp only [FiniteStage.Negative, language, hz]
    simp only [effective, withCoefficients, intervalLip_branch z P.translation]
    exact hN

/-- The images of the moving branches stay in the gap for coefficients near `P.translation`. -/
theorem new_images_near (hχ : ∀ j, Continuous (P.cutoff j))
    (hraw : ∀ c, MapsTo (P.raw (.tag c)) I gap) (heff : ∀ e, MapsTo (P.effective (.tag e)) I gap) :
    ∀ᶠ z in 𝓝 P.translation, (∀ c, MapsTo ((P.withCoefficients z).raw (.tag c)) I gap) ∧
      ∀ e, MapsTo ((P.withCoefficients z).effective (.tag e)) I gap := by
  have hnear (g : (J × C → ℝ) → ℝ → ℝ) (hg : Continuous fun p : (J × C → ℝ) × ℝ => g p.1 p.2)
      (hin : MapsTo (g P.translation) I gap) : ∀ᶠ z in 𝓝 P.translation, MapsTo (g z) I gap :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      hg.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hin hx))
  exact (eventually_all.mpr fun c => hnear (fun z => (P.withCoefficients z).raw (.tag c))
    (by unfold raw withCoefficients; fun_prop (disch := exact hχ _)) (hraw c)).and
    (eventually_all.mpr fun e => hnear (fun z => (P.withCoefficients z).effective (.tag e))
      (by unfold effective branch withCoefficients; fun_prop) (heff e))

end SmoothDimensionDrop.RecordedStage.Model
