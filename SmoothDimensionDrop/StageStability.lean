module

public import SmoothDimensionDrop.ParameterBox
public import SmoothDimensionDrop.RecordedStage

@[expose] public section

/-! # Stability of a finite physical recording under changes of translation coefficients -/

namespace SmoothDimensionDrop.RecordedStage.Model

open Filter Topology Set BlockGeometry
open scoped ContDiff

variable {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
variable (P : Model C J r)

/-- Move every coefficient while retaining the finite family of physical cutoffs. -/
def withCoefficients (z : J × C → ℝ) : Model C J r := { P with translation := z }

/-- The change of a tagged branch is the sum of its coefficient increments. -/
noncomputable def increment (z : J × C → ℝ) (c : C) (x : ℝ) : ℝ :=
  ∑ j, (z (j,c)-P.translation (j,c))*P.cutoff j x

omit [Fintype C] in
theorem raw_increment (z : J × C → ℝ) (c : C) (x : ℝ) :
    (P.withCoefficients z).raw (.tag c) x = P.raw (.tag c) x + P.increment z c x := by
  simp only [raw,withCoefficients,increment,sub_mul,Finset.sum_sub_distrib]
  ring

/-- One coefficient neighbourhood gives a global derivative budget for every
one of the actually added maps. -/
theorem increment_small (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j))
    (hc : ∀ j, HasCompactSupport (P.cutoff j)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 P.translation, ∀ c (l : ℕ), l ≤ k → ∀ x,
      |iteratedDeriv l (P.increment z c) x| < ε := by
  choose M _ hb using fun j => (hc j).exists_bound_iteratedFDeriv (hs j) k
  have hsmall (c : C) : ∀ᶠ z in 𝓝 P.translation, ∑ j, |z (j,c)-P.translation (j,c)| * M j < ε :=
    (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_all.mpr hsmall] with z hz c l hl x
  rw [show P.increment z c = fun t => ∑ j, (z (j,c)-P.translation (j,c))*P.cutoff j t from rfl,
    iteratedDeriv_fun_sum (fun j _ => (contDiff_const.mul ((hs j).of_le (by simp))).contDiffAt)]
  simp_rw [iteratedDeriv_const_mul_field]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_lt (hz c)
  rw [abs_mul]
  gcongr
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hb j l hl x

omit [Fintype C] in
theorem increment_smooth (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (z : J × C → ℝ) (c : C) :
    ContDiff ℝ ∞ (P.increment z c) :=
  ContDiff.sum fun j _ => contDiff_const.mul (hs j)

/-- For sufficiently small coefficient changes all added maps remain interval
contractions and all finite recorded addresses stay frozen. The margin is
only required for the images of branches whose coefficients can change. -/
theorem stable_neighbourhood {b : ℝ} (h : P.Valid b)
    (hs : ∀ j, ContDiff ℝ ∞ (P.cutoff j)) (hc : ∀ j, HasCompactSupport (P.cutoff j))
    (hm : ∀ c, MapsTo (P.raw (.tag c)) I gap)
    (he : ∀ e, MapsTo (P.effective (.tag e)) I gap) :
    ∃ β : ℝ, ∀ᶠ z in 𝓝 P.translation,
      (P.withCoefficients z).Valid β ∧ (P.withCoefficients z).address = P.address := by
  let obs (x : ℝ) := (P.mark x, fun j => P.cutoff j x)
  obtain ⟨δ,hδ,hflat⟩ := uniform_flatness (P.compact_attractor h) obs fun x hx => by
    have hx' := mem_of_mem_nhds (h.flat x hx)
    filter_upwards [h.flat x hx] with y hy
    exact Prod.ext hy.1 (funext fun j => (hy.2 j).trans (hx'.2 j).symm)
  let β := (1+b)/2
  have hβ : b < β := by dsimp [β]; linarith [h.lt_one]
  have hβ' : β < 1 := by dsimp [β]; linarith [h.lt_one]
  have hβ0 := h.nonneg.trans hβ.le
  let ε := min (1/12) (min (β-b) (δ*(1-β)/2))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (sub_pos.mpr hβ)
    (by have := sub_pos.mpr hβ'; positivity))
  have hεη : ε ≤ 1/12 := min_le_left _ _
  have hεb : ε ≤ β-b := (min_le_right ..).trans (min_le_left ..)
  have hεδ : ε/(1-β) < δ := (div_lt_iff₀ (sub_pos.mpr hβ')).mpr (((min_le_right ..).trans
    (min_le_right ..)).trans_lt (half_lt_self (mul_pos hδ (sub_pos.mpr hβ'))))
  refine ⟨β,?_⟩
  filter_upwards [P.increment_small hs hc 1 hε,Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/12)]
    with z hz hzc
  let R := P.withCoefficients z
  have h0 (c : C) (x : ℝ) : |P.increment z c x| ≤ ε := by
    simpa using (hz c 0 (by omega) x).le
  have h1 (c : C) (x y : ℝ) : |P.increment z c x-P.increment z c y| ≤ ε * |x-y| := by
    have hd := (P.increment_smooth hs z c).differentiable (by simp)
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => (by simpa using (hz c 1 le_rfl x).le :
        ‖deriv (P.increment z c) x‖ ≤ ε)) (Set.mem_univ y) (Set.mem_univ x)
  have Hold : Contracts P.raw β := ⟨h.full_contracts.maps,fun a x hx y hy =>
    (h.full_contracts.bound a x hx y hy).trans (mul_le_mul_of_nonneg_right hβ.le (abs_nonneg _))⟩
  have Heff : Contracts P.effective β := ⟨h.recorded_contracts.maps,fun a x hx y hy =>
    (h.recorded_contracts.bound a x hx y hy).trans
      (mul_le_mul_of_nonneg_right hβ.le (abs_nonneg _))⟩
  have hraw : Contracts R.raw β := by
    refine ⟨fun a x hx => ?_,fun a x hx y hy => ?_⟩ <;> rcases a with _|_|c
    · exact Hold.maps .old hx
    · exact Hold.maps .reset hx
    · have hh := hm c hx
      have H := abs_le.mp (h0 c x)
      rw [P.raw_increment]
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · exact Hold.bound .old x hx y hy
    · exact Hold.bound .reset x hx y hy
    · rw [P.raw_increment,P.raw_increment,add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (h.full_contracts.bound _ x hx y hy)
        (h1 c x y)).trans ?_)
      rw [← add_mul]; gcongr; linarith
  have heff : Contracts R.effective β := by
    refine ⟨fun a x hx => ?_,fun a x hx y hy => ?_⟩
    · rcases a with _|_|e
      · exact Heff.maps .old hx
      · exact Heff.maps .reset hx
      · have hh := he e hx
        have H := abs_lt.mp ((dist_le_pi_dist z P.translation e).trans_lt hzc)
        change r*x+1/6+z e ∈ Icc 0 1
        change r*x+1/6+P.translation e ∈ gap at hh
        exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · have : R.effective a x - R.effective a y = P.effective a x - P.effective a y := by
        cases a <;> simp [R,effective,branch,withCoefficients]
      exact this ▸ Heff.bound a x hx y hy
  have hu (a : Letter C) (x : ℝ) : |R.raw a x - P.raw a x| ≤ ε := by
    rcases a with _|_|c <;> try simpa [R,raw,withCoefficients] using hε.le
    simpa [R,P.raw_increment] using h0 c x
  have hp (n : ℕ) (v : ℕ → Letter C) :
      |prefixValue R.raw n v 0 - prefixValue P.raw n v 0| ≤ ε/(1-β) := by
    induction n generalizing v with
    | zero => simpa [prefixValue] using div_nonneg hε.le (sub_nonneg.mpr hβ'.le)
    | succ n ih =>
      calc
        _ ≤ _ := abs_sub_le _ (R.raw (v 0) (prefixValue P.raw n (shift v) 0)) _
        _ ≤ β*(ε/(1-β))+ε := add_le_add ((hraw.bound _ _ (prefix_mem hraw n _)
          _ (prefix_mem Hold n (shift v))).trans
            (mul_le_mul_of_nonneg_left (ih (shift v)) hβ0)) (hu _ _)
        _ = _ := by field_simp [(sub_pos.mpr hβ').ne']; ring
  have H (v : ℕ → Letter C) : ∀ᶠ y in 𝓝 (project R.raw v), obs y = obs (project P.raw v) :=
    hflat _ ⟨v,rfl⟩ _ ((le_of_tendsto' ((tendsto_project hraw hβ0 hβ' v).sub
      (tendsto_project Hold hβ0 hβ' v)).abs fun n => hp n v).trans_lt hεδ)
  have hmark (v : ℕ → Letter C) : R.mark (project R.raw v) = P.mark (project P.raw v) :=
    congrArg Prod.fst (H v).self_of_nhds
  refine ⟨⟨hβ',hraw,heff,?_⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    have hP := mem_of_mem_nhds (h.flat _ (show project P.raw v ∈ P.attractor from ⟨v,rfl⟩))
    filter_upwards [H v] with y hy
    rw [hmark]
    exact ⟨congrArg Prod.fst hy,fun j => (congrFun (congrArg Prod.snd hy) j).trans (hP.2 j)⟩
  · funext v n
    unfold address label
    rw [hmark]

end SmoothDimensionDrop.RecordedStage.Model
