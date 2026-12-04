module

public import SmoothDimensionDrop.TranslationEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

/-!
# Geometry of the recorded interval branches

A code is the limit of its finite interval compositions. We compare codes at
different translations directly.
-/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

/-- The orbit of an endpoint under the first `n` letters, outermost first. -/
def prefixValue {A : Type*} (g : A → ℝ → ℝ) : ℕ → (ℕ → A) → ℝ → ℝ
  | 0, _, x => x
  | n+1, ω, x => g (ω 0) (prefixValue g n (fun i => ω (i+1)) x)

def shift {A : Type*} (x : ℕ → A) : ℕ → A := fun i => x (i+1)

def drop {A : Type*} (n : ℕ) (x : ℕ → A) : ℕ → A := fun i => x (i+n)

/-- Invariant interval and a common contraction bound. -/
structure Contracts {A : Type*} (g : A → ℝ → ℝ) (b : ℝ) : Prop where
  maps : ∀ a, MapsTo (g a) (Icc 0 1) (Icc 0 1)
  bound : ∀ a, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |g a x-g a y| ≤ b*|x-y|

theorem prefix_mem {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b)
    (n : ℕ) (ω : ℕ → A) : prefixValue g n ω 0 ∈ Icc (0:ℝ) 1 := by
  induction n generalizing ω with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih => exact hg.maps _ (ih _)

/-- The interval projection, defined for every sequence of symbols. -/
noncomputable def project {A : Type*} (g : A → ℝ → ℝ) (ω : ℕ → A) : ℝ :=
  limUnder atTop (fun n => prefixValue g n ω 0)

theorem tendsto_project {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    Tendsto (fun n => prefixValue g n ω 0) atTop (𝓝 (project g ω)) := by
  refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_tendsto_0' (fun n : ℕ => b^n)
    (fun n m hn => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb'))
  induction n generalizing m ω with
  | zero =>
    have h := prefix_mem hg m ω
    simpa [prefixValue, abs_of_nonneg h.1] using h.2
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ']
    exact (hg.bound _ _ (prefix_mem hg _ _) _ (prefix_mem hg _ _)).trans
      (mul_le_mul_of_nonneg_left (ih _ _ (by omega)) hb)

theorem project_mem {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    project g ω ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_project hg hb hb' ω)
    (Eventually.of_forall fun n => prefix_mem hg n ω)

theorem project_rec {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    project g ω = g (ω 0) (project g (shift ω)) := by
  have hlip : LipschitzOnWith ⟨b,hb⟩ (g (ω 0)) (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hg.bound _ x hx y hy
  have ht := (hlip.continuousOn _ (project_mem hg hb hb' (shift ω))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_project hg hb hb' (shift ω),
      Eventually.of_forall fun n => prefix_mem hg n (shift ω)⟩)
  exact tendsto_nhds_unique ((tendsto_project hg hb hb' ω).comp (tendsto_add_atTop_nat 1)) ht

/-- A code is the image of the code of its tail under any finite prefix of its address. -/
theorem project_prefix {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b) (hb : 0 ≤ b)
    (hb' : b < 1) {n : ℕ} (v : Fin n → A) (ω : ℕ → A) (h : ∀ i : Fin n, ω i = v i) :
    project g ω = (List.ofFn v).foldr (fun a h => g a ∘ h) id (project g (drop n ω)) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    have h0 : ω 0 = v 0 := h 0
    rw [project_rec hg hb hb' ω, ih (Fin.tail v) (shift ω) fun i => h i.succ, List.ofFn_succ, h0]
    rfl

/-- The original branch, the unshifted gap branch, or a gap branch with its own coordinate. -/
inductive Letter (E : Type*) where
  | old
  | reset
  | tag (e : E)
deriving DecidableEq, Fintype

instance {E : Type*} : Nonempty (Letter E) := ⟨.reset⟩

/-- The original map `x ↦ x/3 + 1/3`. -/
noncomputable def seed (x : ℝ) : ℝ := (1/3)*x+1/3

/-- The original map, the gap map `x ↦ r x + 1/6` and its translates by `z`. -/
noncomputable def branch {E : Type*} (r : ℝ) (z : E → ℝ) : Letter E → ℝ → ℝ
  | .old, x => seed x
  | .reset, x => r*x+1/6
  | .tag e, x => r*x+1/6+z e

/-- The gap `(1/12,1/4)`, which contains the images of the gap branches and is disjoint from
`seed '' [0,1] = [1/3,2/3]`. -/
abbrev gap : Set ℝ := Ioo (1/12) (1/4)

theorem affine_step {r a a' x y δ : ℝ} (hr : 0 ≤ r) (hδ : |a'-a| ≤ δ) :
    |(r*y+a')-(r*x+a)| ≤ r*|y-x|+δ := by
  calc
    _ = |r*(y-x)+(a'-a)| := by congr 1; ring
    _ ≤ |r*(y-x)|+|a'-a| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg hr]; gcongr

/-- A signed discrepancy grows at the asserted lower rate when the first letters are
different translation variants. Varying a single coordinate moves every effective code by at
most its change divided by `1-r`, regardless of how many original branches intervene. -/
theorem tag_discrepancy_slope {E : Type*} {r b : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (hb : 0 ≤ b) (hb' : b < 1) {z z' : E → ℝ} (e : E)
    (he : z e ≤ z' e) (hcoord : ∀ i, i ≠ e → z i = z' i)
    (h0 : Contracts (branch r z) b) (h1 : Contracts (branch r z') b)
    (ω τ : ℕ → Letter E) (hω : ω 0 = .tag e)
    (hτ : τ 0 = .reset ∨ ∃ j ≠ e, τ 0 = .tag j) :
    (1-2*r/(1-r))*(z' e-z e) ≤
      (project (branch r z') ω-project (branch r z') τ) -
      (project (branch r z) ω-project (branch r z) τ) := by
  have htail (v : ℕ → Letter E) :
      TailBound r (z e) (z' e) (project (branch r z) v) (project (branch r z') v) := by
    refine le_of_tendsto' ((tendsto_project h1 hb hb' v).sub (tendsto_project h0 hb hb' v)).abs
      fun n => ?_
    induction n generalizing v with
    | zero => simpa [prefixValue] using div_nonneg (abs_nonneg (z' e-z e)) (by linarith : 0 ≤ 1-r)
    | succ n ih =>
      let x := prefixValue (branch r z) n (shift v) 0
      let y := prefixValue (branch r z') n (shift v) 0
      have H : |y-x| ≤ |z' e-z e|/(1-r) := ih (shift v)
      change |branch r z' (v 0) y - branch r z (v 0) x| ≤ _
      have hs : r*|y-x|+|z' e-z e| ≤ |z' e-z e|/(1-r) :=
        (add_le_add_left (mul_le_mul_of_nonneg_left H hr) _).trans_eq
          (by field_simp [(by linarith : 1 - r ≠ 0)]; ring)
      cases v 0 with
      | old =>
        exact (h0.bound .old y (prefix_mem h1 _ _) x (prefix_mem h0 _ _)).trans
          ((mul_le_of_le_one_left (abs_nonneg _) hb'.le).trans H)
      | reset => exact (affine_step (a' := 1/6) (a := 1/6) hr (by simp)).trans hs
      | tag i =>
        have hi : |(1/6+z' i)-(1/6+z i)| ≤ |z' e-z e| := by
          by_cases he : i = e
          · simp [he]
          · simp [hcoord i he]
        simpa [branch, ← add_assoc] using (affine_step hr hi).trans hs
  rw [project_rec h1 hb hb' ω, project_rec h1 hb hb' τ,
    project_rec h0 hb hb' ω, project_rec h0 hb hb' τ, hω]
  rcases hτ with hh | ⟨j,hj,hh⟩
  · rw [hh]
    exact firstDiscrepancy_slope hr he (htail _) (htail _)
  · rw [hh]
    simpa [branch, ← hcoord j hj, add_assoc] using
      firstDiscrepancy_slope (a := 1/6) (b := 1/6+z j) hr he (htail _) (htail _)

/-- The measure on an interval of allowed translations, expressed intrinsically
so that all parameters automatically satisfy the interval constraints. -/
noncomputable abbrev sliceMeasure (Q : Set ℝ) : Measure Q := μH[1]

theorem sliceMeasure_map (Q : Set ℝ) :
    (sliceMeasure Q).map Subtype.val = volume.restrict Q := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply measurable_subtype_coe hS, Measure.restrict_apply hS]
  have hh := (isometry_subtype_coe (s := Q)).hausdorffMeasure_image
    (d := (1 : ℝ)) (Or.inl zero_le_one) (Subtype.val ⁻¹' S)
  simpa [sliceMeasure, Subtype.image_preimage_coe, inter_comm] using hh.symm

theorem finite_sliceMeasure {Q : Set ℝ} (hQ : Bornology.IsBounded Q) :
    IsFiniteMeasure (sliceMeasure Q) := by
  constructor
  have hh := (isometry_subtype_coe (s := Q)).hausdorffMeasure_image
    (d := (1 : ℝ)) (Or.inl zero_le_one) (univ : Set Q)
  rw [image_univ, Subtype.range_coe, hausdorffMeasure_real] at hh
  exact hh ▸ hQ.measure_lt_top

/-- On a slice of translations, a function with lower slope `c > 0` and values in `ball 0 2`
has integrated inverse power at most `c⁻¹` times that of the ball. -/
theorem intrinsic_sliceIntegral {Q : Set ℝ} {f : Q → ℝ} {c : ℝ≥0} {u : ℝ} (hc : 0 < (c : ℝ))
    (hf : Measurable f) (hrange : ∀ x, f x ∈ Metric.ball 0 2)
    (h : ∀ s t : Q, s ≤ t → (c : ℝ)*(t-s) ≤ f t-f s) :
    (∫⁻ z, ‖f z‖ₑ ^ (-u) ∂sliceMeasure Q) ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) *
       ∫⁻ x : ℝ in Metric.ball 0 2, ‖x‖ₑ ^ (-u) := by
  have hanti : AntilipschitzWith c⁻¹ f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm (f x)]; exact this y x (le_of_not_ge hxy)
    rw [Subtype.dist_eq, dist_comm, Real.dist_eq, NNReal.coe_inv, inv_mul_eq_div,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy)), le_div_iff₀' hc,
      Real.dist_eq, abs_sub_comm]
    exact (h x y hxy).trans (le_abs_self _)
  have hdom : (sliceMeasure Q).map f ≤
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • volume.restrict (Metric.ball 0 2) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hf hA, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have heq : f ⁻¹' (A ∩ Metric.ball 0 2) = f ⁻¹' A := by
      ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hrange x⟩⟩
    simpa only [heq, ENNReal.rpow_one, hausdorffMeasure_real] using
      hanti.hausdorffMeasure_preimage_le (d := (1 : ℝ)) zero_le_one (A ∩ Metric.ball 0 2)
  let k : ℝ → ℝ≥0∞ := fun x => ‖x‖ₑ ^ (-u)
  have hk : Measurable k := by unfold k; fun_prop
  change (∫⁻ z, k (f z) ∂sliceMeasure Q) ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x in Metric.ball 0 2, k x
  rw [← lintegral_map hk hf, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hdom le_rfl

/-- Measurability of a code in a parameter needs only the restriction of each branch to the
invariant interval. The address may depend on the parameter. -/
theorem measurable_project_at_on {Θ A : Type*} [MeasurableSpace Θ] (g : Θ → A → ℝ → ℝ)
    {b : ℝ} (hg : ∀ z, Contracts (g z) b) (hb : 0 ≤ b) (hb' : b < 1) (ω : Θ → ℕ → A)
    (hgm : ∀ k, Measurable fun p : Θ × Icc (0:ℝ) 1 => g p.1 (ω p.1 k) p.2) :
    Measurable (fun z => project (g z) (ω z)) := by
  have hm (n : ℕ) : ∀ v : Θ → ℕ → A, (∀ k, Measurable fun p : Θ × Icc (0:ℝ) 1 =>
      g p.1 (v p.1 k) p.2) → Measurable fun z => prefixValue (g z) n (v z) 0 := by
    induction n with
    | zero => exact fun _ _ => measurable_const
    | succ n ih =>
      intro v hv
      exact (hv 0).comp (measurable_id.prodMk ((ih _ fun k => hv (k+1)).subtype_mk
        (h := fun z => prefix_mem (hg z) n (shift (v z)))))
  exact measurable_of_tendsto_metrizable' atTop (fun n => hm n ω hgm)
    (tendsto_pi_nhds.mpr fun z => tendsto_project (hg z) hb hb' (ω z))

/-- Integrated over the product of the translation intervals, the energy of two codes whose
first letters are a tagged variant and a different affine variant is uniformly bounded. -/
theorem tagged_box_energy {E : Type*} [Fintype E] (Q : E → Set ℝ)
    (hQ : ∀ i, Bornology.IsBounded (Q i)) {r b u : ℝ} (hr : 0 ≤ r)
    (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1) (hu : u < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch r (fun i => z i)) b)
    (hgm : ∀ a, Measurable fun p : (∀ i, Q i) × Icc (0:ℝ) 1 => branch r (fun i => p.1 i) a p.2) :
    ∃ C < ∞, ∀ e (ω τ : ℕ → Letter E), ω 0 = .tag e → (τ 0 = .reset ∨ ∃ j ≠ e, τ 0 = .tag j) →
      (∫⁻ z, edist (project (branch r (fun i => z i)) ω)
        (project (branch r (fun i => z i)) τ) ^ (-u)
          ∂Measure.pi (fun i => sliceMeasure (Q i))) ≤ C := by
  classical
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  have hc₀ : 0 < 1 - 2*r/(1-r) := sub_pos.2 ((div_lt_iff₀ (by linarith)).2 (by linarith))
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = 1 - 2*r/(1-r) := ⟨⟨_, hc₀.le⟩, rfl⟩
  let B (e : E) := ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (∫⁻ x : ℝ in Metric.ball 0 2, ‖x‖ₑ ^ (-u)) *
    Measure.pi (fun i : ↥(Finset.univ.erase e) => sliceMeasure (Q i)) univ
  have hI : (∫⁻ x : ℝ in Metric.ball 0 2, ‖x‖ₑ ^ (-u)) < ∞ := by
    have hi : IntegrableOn (fun x : ℝ => ‖x‖ ^ (-u)) (Metric.ball 0 2) := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := u) (by simp)
      · simpa using hu
      · filter_upwards with x
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (-u))]
      · exact (measurable_norm.pow_const (-u)).aestronglyMeasurable
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.lintegral_lt_top
    filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with x hx
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx), Real.norm_eq_abs]
  refine ⟨∑ e, B e, ENNReal.sum_lt_top.2 fun e _ => ENNReal.mul_lt_top (ENNReal.mul_lt_top
    ENNReal.coe_lt_top hI) (measure_lt_top _ _), fun e ω τ hω hτ => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := B) (fun _ _ => zero_le) (Finset.mem_univ e))
  let G (z : ∀ i, Q i) := branch r (fun i => z i)
  let f (z : ∀ i, Q i) := project (G z) ω - project (G z) τ
  have hfm : Measurable f := (measurable_project_at_on G hg hb hb' _ fun k => hgm (ω k)).sub
    (measurable_project_at_on G hg hb hb' _ fun k => hgm (τ k))
  simp_rw [edist_eq_enorm_sub]
  rcases isEmpty_or_nonempty (∀ i, Q i) with h | ⟨⟨z₀⟩⟩
  · simp
  rw [lintegral_eq_lmarginal_univ z₀,
    lmarginal_erase' _ (hfm.enorm.pow_const _) (Finset.mem_univ e)]
  refine (lmarginal_mono (fun z => intrinsic_sliceIntegral (hc ▸ hc₀)
    (hfm.comp (measurable_update z)) (fun x => ?_) fun s t hst => ?_) z₀).trans_eq ?_
  · have hx := project_mem (hg (Function.update z e x)) hb hb' ω
    have hy := project_mem (hg (Function.update z e x)) hb hb' τ
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Function.comp_apply, f, G]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · simpa [f, G, hc] using tag_discrepancy_slope hr (by linarith) hb hb' e
      (z := fun i => (Function.update z e s i : ℝ))
      (z' := fun i => (Function.update z e t i : ℝ)) (by simpa using hst)
      (fun i hi => by simp [Function.update_of_ne hi]) (hg _) (hg _) ω τ hω hτ
  · simp [lmarginal, B]

end SmoothDimensionDrop.BlockGeometry
