module

public import SmoothDimensionDrop.ParameterBox
public import SmoothDimensionDrop.RecordedStage

@[expose] public section

/-! # Stability of a finite physical recording under changes of translation coefficients -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Filter Topology Set BlockGeometry
open scoped ContDiff

variable {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]
variable (P : Model O C J)

/-- Move every coefficient while retaining the finite family of physical cutoffs. -/
def withCoefficients (z : J × C → ℝ) : Model O C J := { P with translation := z }

/-- Uniform control of the physical coding maps keeps both the ambient flat
cutoff neighbourhoods and every full address unchanged. -/
theorem stable_of_project_close {b : ℝ} (h : P.Valid b) :
    ∃ δ > 0, ∀ z : J × C → ℝ, ∀ β : ℝ, 0 ≤ β → β < 1 →
      Contracts (P.withCoefficients z).raw β → Contracts (P.withCoefficients z).effective β →
      (∀ v, dist (project (P.withCoefficients z).raw v) (project P.raw v) < δ) →
      (P.withCoefficients z).Valid β ∧ (P.withCoefficients z).address = P.address := by
  classical
  let obs (x : ℝ) := (P.mark x, fun j => P.cutoff j x)
  have hc (x : ℝ) (hx : x ∈ P.attractor) : ∀ᶠ y in 𝓝 x, obs y = obs x := by
    have hflat := h.flat x hx
    have hx' := mem_of_mem_nhds hflat
    filter_upwards [hflat] with y hy
    exact Prod.ext hy.1 (funext fun j => (hy.2 j).trans (hx'.2 j).symm)
  obtain ⟨δ,hδ,hs⟩ := uniform_flatness (P.compact_attractor h) obs hc
  refine ⟨δ,hδ,?_⟩
  intro z β hβ hβ' hraw heff hclose
  let R := P.withCoefficients z
  have H (v : ℕ → Letter O C) : ∀ᶠ y in 𝓝 (project R.raw v), obs y = obs (project P.raw v) :=
    hs _ ⟨v,rfl⟩ _ (hclose v)
  have hmark (v : ℕ → Letter O C) : P.mark (project R.raw v) = P.mark (project P.raw v) :=
    congrArg Prod.fst (show obs (project R.raw v) = obs (project P.raw v) from (H v).self_of_nhds)
  constructor
  · refine ⟨hβ,hβ',hraw,heff,?_⟩
    rintro _ ⟨v,rfl⟩
    have Hold := mem_of_mem_nhds (h.flat _ (show project P.raw v ∈ P.attractor from ⟨v,rfl⟩))
    filter_upwards [H v] with y hy
    have hcut := congrArg Prod.snd hy
    change P.mark y = P.mark (project R.raw v) ∧ _
    refine ⟨(congrArg Prod.fst hy).trans (hmark v).symm,?_⟩
    intro j
    change P.cutoff j y = if P.mark (project R.raw v) = some j then 1 else 0
    rw [hmark]
    exact (congrFun hcut j).trans (Hold.2 j)
  · funext v n
    unfold address
    cases v n with
    | old i => rfl
    | reset => rfl
    | tag c =>
      change (match P.mark (project R.raw (drop v (n+1))) with
        | none => Letter.reset | some j => Letter.tag (j,c)) = _
      rw [hmark]; rfl

/-- The change of a tagged branch is the sum of its coefficient increments. -/
noncomputable def increment (z : J × C → ℝ) (c : C) (x : ℝ) : ℝ :=
  ∑ j, (z (j,c)-P.translation (j,c))*P.cutoff j x

omit [Fintype O] [Fintype C] in
theorem raw_increment (z : J × C → ℝ) (c : C) (x : ℝ) :
    (P.withCoefficients z).raw (.tag c) x = P.raw (.tag c) x + P.increment z c x := by
  simp only [raw,withCoefficients,increment,sub_mul,Finset.sum_sub_distrib]
  ring

omit [Fintype O] in
/-- One coefficient neighbourhood gives a global derivative budget for every
one of the actually added maps. -/
theorem increment_small (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j))
    (hc : ∀ j, HasCompactSupport (P.cutoff j)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 P.translation, ∀ c (l : ℕ), l ≤ k → ∀ x,
      |iteratedDeriv l (P.increment z c) x| < ε := by
  classical
  apply Filter.eventually_all.mpr
  intro c
  have H := eventually_small_Ck (fun j => P.translation (j,c)) (fun (_ : Unit) j => P.cutoff j)
    (fun _ => hs) (fun _ => hc) k hε
  have hc' : Continuous fun (z : J × C → ℝ) j => z (j,c) := by fun_prop
  exact ((hc'.tendsto _).eventually H).mono fun _ hz => hz ()

omit [Fintype O] [Fintype C] in
theorem increment_smooth (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (z : J × C → ℝ) (c : C) :
    ContDiff ℝ ∞ (P.increment z c) :=
  ContDiff.sum fun j _ => contDiff_const.mul (hs j)

/-- For sufficiently small coefficient changes all added maps remain interval
contractions and all finite recorded addresses stay frozen. The margin is
only required for the images of branches whose coefficients can change. -/
theorem stable_neighbourhood {b : ℝ} (h : P.Valid b)
    (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (hc : ∀ j, HasCompactSupport (P.cutoff j))
    {η : ℝ} (hη : 0 < η)
    (hm : ∀ c, MapsTo (P.raw (.tag c)) BlockGeometry.unitInterval (Icc η (1-η)))
    (he : ∀ e, MapsTo (P.effective (.tag e)) BlockGeometry.unitInterval (Icc η (1-η))) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ᶠ z in 𝓝 P.translation,
      (P.withCoefficients z).Valid β ∧ (P.withCoefficients z).address = P.address := by
  classical
  let β := (1+b)/2
  have hβ : b < β := by dsimp [β]; linarith [h.lt_one]
  have hβ' : β < 1 := by dsimp [β]; linarith [h.lt_one]
  have hβ0 := h.nonneg.trans hβ.le
  obtain ⟨δ,hδ,hstable⟩ := P.stable_of_project_close h
  let ε := min η (min (β-b) (δ*(1-β)/2))
  have hε : 0 < ε := lt_min hη (lt_min (sub_pos.mpr hβ) (half_pos (mul_pos hδ (sub_pos.mpr hβ'))))
  have hεη : ε ≤ η := min_le_left _ _
  have hεb : ε ≤ β-b := (min_le_right ..).trans (min_le_left ..)
  have hεδ : ε/(1-β) < δ := by
    apply (div_lt_iff₀ (sub_pos.mpr hβ')).mpr
    exact ((min_le_right ..).trans (min_le_right ..) : ε ≤ δ*(1-β)/2).trans_lt
      (half_lt_self (mul_pos hδ (sub_pos.mpr hβ')))
  have hcoord : ∀ᶠ z in 𝓝 P.translation, ∀ e, |z e-P.translation e| < η := by
    apply Filter.eventually_all.mpr
    intro e
    have H : Continuous fun z : J × C → ℝ => |z e-P.translation e| := by fun_prop
    exact H.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
  refine ⟨β,hβ0,hβ',?_⟩
  filter_upwards [P.increment_small hs hc 1 hε,hcoord] with z hz hzc
  let R := P.withCoefficients z
  have h0 (c : C) (x : ℝ) : |P.increment z c x| ≤ ε := by
    simpa using (hz c 0 (by omega) x).le
  have h1 (c : C) (x y : ℝ) : |P.increment z c x-P.increment z c y| ≤ ε * |x-y| := by
    have hd := (P.increment_smooth hs z c).differentiable (by simp)
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => (by simpa using (hz c 1 le_rfl x).le : ‖deriv (P.increment z c) x‖ ≤ ε))
      (Set.mem_univ y) (Set.mem_univ x)
  have Hold : Contracts P.raw β := ⟨h.full_contracts.maps,fun a x hx y hy =>
    (h.full_contracts.bound a x hx y hy).trans (mul_le_mul_of_nonneg_right hβ.le (abs_nonneg _))⟩
  have Heff : Contracts P.effective β := ⟨h.recorded_contracts.maps,fun a x hx y hy =>
    (h.recorded_contracts.bound a x hx y hy).trans (mul_le_mul_of_nonneg_right hβ.le (abs_nonneg _))⟩
  have hraw : Contracts R.raw β := by
    constructor
    · intro a x hx
      cases a with
      | old i => exact Hold.maps (.old i) hx
      | reset => exact Hold.maps .reset hx
      | tag c =>
        rw [show R.raw (.tag c) x = _ from P.raw_increment z c x]
        have hh := hm c hx
        have H := abs_le.mp (h0 c x)
        exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · intro a x hx y hy
      cases a with
      | old i => exact Hold.bound (.old i) x hx y hy
      | reset => exact Hold.bound .reset x hx y hy
      | tag c =>
        change |(P.withCoefficients z).raw (.tag c) x-(P.withCoefficients z).raw (.tag c) y| ≤ _
        rw [P.raw_increment,P.raw_increment]
        calc
          _ = |(P.raw (.tag c) x-P.raw (.tag c) y)+(P.increment z c x-P.increment z c y)| := by
            congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ b*|x-y|+ε*|x-y| := add_le_add (h.full_contracts.bound _ x hx y hy) (h1 c x y)
          _ ≤ β*|x-y| := by rw [← add_mul]; gcongr; linarith
  have heff : Contracts R.effective β := by
    constructor
    · intro a x hx
      cases a with
      | old i => exact Heff.maps (.old i) hx
      | reset => exact Heff.maps .reset hx
      | tag e =>
        have hh := he e hx
        have H := abs_lt.mp (hzc e)
        change P.ratio*x+P.offset+z e ∈ Icc 0 1
        change P.ratio*x+P.offset+P.translation e ∈ Icc η (1-η) at hh
        exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · intro a x hx y hy
      cases a with
      | old i => exact Heff.bound (.old i) x hx y hy
      | reset => exact Heff.bound .reset x hx y hy
      | tag e =>
        simpa [R,effective,branch,withCoefficients] using Heff.bound (.tag e) x hx y hy
  apply hstable z β hβ0 hβ' hraw heff
  intro v
  change |project R.raw v-project P.raw v| < δ
  apply lt_of_le_of_lt (project_perturb Hold hraw hβ0 hβ' hε.le _ v) hεδ
  intro a x _
  cases a with
  | old i => simpa [R,raw,withCoefficients] using hε.le
  | reset => simpa [R,raw,withCoefficients] using hε.le
  | tag c =>
    change |(P.withCoefficients z).raw (.tag c) x - P.raw (.tag c) x| ≤ ε
    simpa [P.raw_increment] using h0 c x

end SmoothDimensionDrop.RecordedStage.Model
