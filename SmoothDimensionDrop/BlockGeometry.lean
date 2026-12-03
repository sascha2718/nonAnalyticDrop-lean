module

public import SmoothDimensionDrop.TranslationEnergy

@[expose] public section

/-!
# Geometry of the recorded interval branches

A code is the limit of its finite interval compositions. We compare codes at
different translations directly, allowing nonlinear and orientation-reversing
original branches.
-/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

abbrev unitInterval := Icc (0 : ℝ) 1

/-- The orbit of an endpoint under the first `n` letters, outermost first. -/
def prefixValue {A : Type*} (g : A → ℝ → ℝ) : ℕ → (ℕ → A) → ℝ → ℝ
  | 0, _, x => x
  | n+1, ω, x => g (ω 0) (prefixValue g n (fun i => ω (i+1)) x)

def shift {A : Type*} (x : ℕ → A) : ℕ → A := fun i => x (i+1)

/-- Invariant interval and a common contraction bound. -/
structure Contracts {A : Type*} (g : A → ℝ → ℝ) (b : ℝ) : Prop where
  maps : ∀ a, MapsTo (g a) unitInterval unitInterval
  bound : ∀ a, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |g a x-g a y| ≤ b*|x-y|

theorem prefix_mem {A : Type*} {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b)
    (n : ℕ) (ω : ℕ → A) {x : ℝ} (hx : x ∈ unitInterval) : prefixValue g n ω x ∈ unitInterval := by
  induction n generalizing ω with
  | zero => exact hx
  | succ n ih => exact hg.maps _ (ih _)

theorem prefix_cauchy_bound {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (n m : ℕ) (hn : n ≤ m) (ω : ℕ → A) :
    |prefixValue g n ω 0 - prefixValue g m ω 0| ≤ b^n := by
  have hz : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  induction n generalizing m ω with
  | zero =>
    have h := prefix_mem hg m ω hz
    simpa [prefixValue, abs_of_nonneg h.1] using h.2
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      calc
        _ ≤ b * |prefixValue g n (shift ω) 0-prefixValue g m (shift ω) 0| :=
          hg.bound _ _ (prefix_mem hg _ _ hz) _ (prefix_mem hg _ _ hz)
        _ ≤ b * b^n := mul_le_mul_of_nonneg_left (ih _ (by omega) _) hb
        _ = _ := (pow_succ' _ _).symm

/-- The interval projection, defined for every sequence of symbols. -/
noncomputable def project {A : Type*} (g : A → ℝ → ℝ) (ω : ℕ → A) : ℝ :=
  limUnder atTop (fun n => prefixValue g n ω 0)

theorem tendsto_project {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    Tendsto (fun n => prefixValue g n ω 0) atTop (𝓝 (project g ω)) := by
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => b^n)
  · intro n m hn
    exact prefix_cauchy_bound hg hb n m hn ω
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one hb hb'

theorem project_mem {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    project g ω ∈ unitInterval :=
  isClosed_Icc.mem_of_tendsto (tendsto_project hg hb hb' ω)
    (Eventually.of_forall fun n => prefix_mem hg n ω ⟨le_rfl, zero_le_one⟩)

theorem project_rec {A : Type*} {g : A → ℝ → ℝ} {b : ℝ}
    (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    project g ω = g (ω 0) (project g (shift ω)) := by
  have hlip : LipschitzOnWith ⟨b,hb⟩ (g (ω 0)) unitInterval :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hg.bound _ x hx y hy
  have ht := (hlip.continuousOn _ (project_mem hg hb hb' (shift ω))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_project hg hb hb' (shift ω),
      Eventually.of_forall fun n => prefix_mem hg n (shift ω) ⟨le_rfl,zero_le_one⟩⟩)
  exact tendsto_nhds_unique ((tendsto_project hg hb hb' ω).comp (tendsto_add_atTop_nat 1)) ht

/-- Original branch, unshifted gap branch, or a gap branch with its own coordinate. -/
inductive Letter (O E : Type*) where
  | old (i : O)
  | reset
  | tag (e : E)
deriving DecidableEq

def branch {O E : Type*} (F : O → ℝ → ℝ) (r d : ℝ) (z : E → ℝ) :
    Letter O E → ℝ → ℝ
  | .old i, x => F i x
  | .reset, x => r*x+d
  | .tag e, x => r*x+d+z e

theorem affine_step {r a a' x y δ : ℝ} (hr : 0 ≤ r) (hδ : |a'-a| ≤ δ) :
    |(r*y+a')-(r*x+a)| ≤ r*|y-x|+δ := by
  calc
    _ = |r*(y-x)+(a'-a)| := by congr 1; ring
    _ ≤ |r*(y-x)|+|a'-a| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg hr]; gcongr

/-- Varying a single coordinate moves every effective code by at most
its change divided by `1-r`, regardless of how many old branches intervene. -/
theorem project_coordinate {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (hb : 0 ≤ b) (hb' : b < 1) {z z' : E → ℝ} (e : E)
    (hcoord : ∀ i, i ≠ e → z i = z' i)
    (h0 : Contracts (branch F r d z) b) (h1 : Contracts (branch F r d z') b)
    (ω : ℕ → Letter O E) :
    TailBound r (z e) (z' e) (project (branch F r d z) ω) (project (branch F r d z') ω) := by
  apply tailBound_limit (tendsto_project h0 hb hb' ω) (tendsto_project h1 hb hb' ω)
  intro n
  have hz : (0 : ℝ) ∈ unitInterval := ⟨le_rfl,zero_le_one⟩
  induction n generalizing ω with
  | zero => simpa [prefixValue, TailBound] using
      div_nonneg (abs_nonneg (z' e-z e)) (by linarith : 0 ≤ 1-r)
  | succ n ih =>
    let x := prefixValue (branch F r d z) n (shift ω) 0
    let y := prefixValue (branch F r d z') n (shift ω) 0
    have H : |y-x| ≤ |z' e-z e|/(1-r) := ih (shift ω)
    change |branch F r d z' (ω 0) y - branch F r d z (ω 0) x| ≤ _
    have hs : r*|y-x|+|z' e-z e| ≤ |z' e-z e|/(1-r) := by
      calc
        _ ≤ r*(|z' e-z e|/(1-r))+|z' e-z e| := by gcongr
        _ = _ := by
          rw [eq_div_iff (by linarith : (1-r) ≠ 0), add_mul, mul_assoc,
            div_mul_cancel₀ _ (by linarith : (1-r) ≠ 0)]
          ring
    cases h : ω 0 with
    | old i =>
      exact ((h0.bound (.old i) y (prefix_mem h1 _ _ hz) x (prefix_mem h0 _ _ hz)).trans
        ((mul_le_mul_of_nonneg_right hb'.le (abs_nonneg (y-x))).trans
          (by simpa using H : 1 * |y-x| ≤ _)))
    | reset => exact (affine_step (a' := d) (a := d) hr (by simp)).trans hs
    | tag i =>
      by_cases he : i = e
      · subst i
        simpa [branch, ← add_assoc] using
          (affine_step (a' := d+z' e) (a := d+z e) hr (by simp)).trans hs
      · simpa [branch, ← add_assoc] using
          (affine_step (a' := d+z' i) (a := d+z i) hr (by simp [hcoord i he])).trans hs

/-- A signed discrepancy grows at the asserted lower rate when the first
letters are different translation variants. -/
theorem tag_discrepancy_slope {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (hb : 0 ≤ b) (hb' : b < 1) {z z' : E → ℝ} (e : E)
    (he : z e ≤ z' e) (hcoord : ∀ i, i ≠ e → z i = z' i)
    (h0 : Contracts (branch F r d z) b) (h1 : Contracts (branch F r d z') b)
    (ω τ : ℕ → Letter O E) (hω : ω 0 = .tag e)
    (hτ : τ 0 = .reset ∨ ∃ j ≠ e, τ 0 = .tag j) :
    (1-2*r/(1-r))*(z' e-z e) ≤
      (project (branch F r d z') ω-project (branch F r d z') τ) -
      (project (branch F r d z) ω-project (branch F r d z) τ) := by
  have htail (v : ℕ → Letter O E) := project_coordinate F hr hr' hb hb' e hcoord h0 h1 (shift v)
  rw [project_rec h1 hb hb' ω, project_rec h1 hb hb' τ,
    project_rec h0 hb hb' ω, project_rec h0 hb hb' τ, hω]
  rcases hτ with hh | ⟨j,hj,hh⟩
  · rw [hh]
    exact firstDiscrepancy_slope hr he (htail ω) (htail τ)
  · rw [hh]
    simpa [branch, ← hcoord j hj, add_assoc] using
      firstDiscrepancy_slope (a := d) (b := d+z j) hr he (htail ω) (htail τ)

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

theorem finite_sliceMeasure {Q : Set ℝ} (hQ : Bornology.IsBounded Q) : IsFiniteMeasure (sliceMeasure Q) := by
  constructor
  have hh := (isometry_subtype_coe (s := Q)).hausdorffMeasure_image
    (d := (1 : ℝ)) (Or.inl zero_le_one) (univ : Set Q)
  rw [image_univ, Subtype.range_coe, hausdorffMeasure_real] at hh
  exact hh ▸ hQ.measure_lt_top

theorem intrinsic_sliceIntegral {Q : Set ℝ} {f : Q → ℝ} {C : ℝ≥0} {R u : ℝ}
    (hf : Measurable f) (hrange : ∀ x, f x ∈ Metric.ball 0 R)
    (hanti : AntilipschitzWith C f) :
    (∫⁻ z, ‖f z‖ₑ ^ (-u) ∂sliceMeasure Q) ≤ (C : ℝ≥0∞) *
       ∫⁻ x : ℝ in Metric.ball 0 R, ‖x‖ₑ ^ (-u) := by
  have hdom : (sliceMeasure Q).map f ≤ (C : ℝ≥0∞) • volume.restrict (Metric.ball 0 R) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hf hA, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    have heq : f ⁻¹' (A ∩ Metric.ball 0 R) = f ⁻¹' A := by
      ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hrange x⟩⟩
    simpa only [heq, ENNReal.rpow_one, hausdorffMeasure_real] using
      hanti.hausdorffMeasure_preimage_le (d := (1 : ℝ)) zero_le_one (A ∩ Metric.ball 0 R)
  let k : ℝ → ℝ≥0∞ := fun x => ‖x‖ₑ ^ (-u)
  have hk : Measurable k := by unfold k; fun_prop
  change (∫⁻ z, k (f z) ∂sliceMeasure Q) ≤ (C : ℝ≥0∞) * ∫⁻ x in Metric.ball 0 R, k x
  rw [← lintegral_map hk hf, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hdom le_rfl

/-- Fubini across an arbitrary chosen coordinate of a finite translation box. -/
theorem piBox_integral {n : ℕ} (Q : Fin (n+1) → Set ℝ) (hQ : ∀ i, Bornology.IsBounded (Q i))
    (e : Fin (n+1)) (f : (∀ i, Q i) → ℝ) (hf : Measurable f) {C : ℝ≥0} {R u : ℝ}
    (hR : ∀ z, f z ∈ Metric.ball 0 R)
    (hanti : ∀ θ : (∀ j, Q (e.succAbove j)),
      AntilipschitzWith C (fun x : Q e => f (e.insertNth x θ))) :
    (∫⁻ z, ‖f z‖ₑ ^ (-u) ∂Measure.pi (fun i => sliceMeasure (Q i))) ≤
      ((C : ℝ≥0∞) * ∫⁻ x : ℝ in Metric.ball 0 R, ‖x‖ₑ ^ (-u)) *
        (Measure.pi (fun j => sliceMeasure (Q (e.succAbove j)))) univ := by
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  let iso := MeasurableEquiv.piFinSuccAbove (fun i => Q i) e
  have hi := measurePreserving_piFinSuccAbove (fun i => sliceMeasure (Q i)) e
  let k := fun z => ‖f z‖ₑ ^ (-u)
  have hk : Measurable k := hf.enorm.pow_const _
  rw [show (∫⁻ z, ‖f z‖ₑ ^ (-u) ∂Measure.pi (fun i => sliceMeasure (Q i))) =
      (∫⁻ p, k (iso.symm p) ∂(sliceMeasure (Q e)).prod
        (Measure.pi (fun j => sliceMeasure (Q (e.succAbove j))))) from
      ((hi.symm iso).lintegral_comp hk).symm]
  rw [lintegral_prod_symm (fun p => k (iso.symm p)) (hk.comp iso.symm.measurable).aemeasurable, ← lintegral_const]
  exact lintegral_mono fun θ => intrinsic_sliceIntegral
    (hf.comp (iso.symm.measurable.comp (measurable_id.prodMk measurable_const)))
    (fun x => hR _) (hanti θ)

/-- Fixed-code measurability needs only the restriction of each branch to
the invariant interval. -/
theorem measurable_project_at_on {Θ A : Type*} [MeasurableSpace Θ] (g : Θ → A → ℝ → ℝ)
    (hgm : ∀ a, Measurable fun p : Θ × unitInterval => g p.1 a p.2) {b : ℝ}
    (hg : ∀ z, Contracts (g z) b) (hb : 0 ≤ b) (hb' : b < 1) (ω : ℕ → A) :
    Measurable (fun z => project (g z) ω) := by
  have hm (n : ℕ) (v : ℕ → A) : Measurable fun z => prefixValue (g z) n v 0 := by
    induction n generalizing v with
    | zero => exact measurable_const
    | succ n ih =>
      exact (hgm _).comp (measurable_id.prodMk ((ih (shift v)).subtype_mk
        (h := fun z => prefix_mem (hg z) n (shift v) ⟨le_rfl,zero_le_one⟩)))
  exact measurable_of_tendsto_metrizable' atTop (fun n => hm n ω)
    (tendsto_pi_nhds.mpr fun z => tendsto_project (hg z) hb hb' ω)

/-- The inverse lower slope for a varying translation coordinate. -/
noncomputable def invSlope (r : ℝ) (hr : r < 1/3) : ℝ≥0 :=
  (⟨1-2*r/(1-r), (firstDiscrepancy_slope_pos hr).le⟩ : ℝ≥0)⁻¹

/-- The lemma on a single tagged first difference, now integrated over the
genuine product measure of all translation intervals. -/
theorem tagged_box_energy {O : Type*} {n : ℕ} (Q : Fin (n+1) → Set ℝ)
    (hQ : ∀ i, Bornology.IsBounded (Q i)) (F : O → ℝ → ℝ) (hFm : ∀ i, Measurable (fun x : unitInterval => F i x))
    {r d b u : ℝ} (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch F r d (fun i => z i)) b)
    (e : Fin (n+1)) (ω τ : ℕ → Letter O (Fin (n+1))) (hω : ω 0 = .tag e)
    (hτ : τ 0 = .reset ∨ ∃ j ≠ e, τ 0 = .tag j) :
    (∫⁻ z, edist (project (branch F r d (fun i => z i)) ω)
        (project (branch F r d (fun i => z i)) τ) ^ (-u)
          ∂Measure.pi (fun i => sliceMeasure (Q i))) ≤
      (invSlope r hr3 : ℝ≥0∞) *
       (∫⁻ x : ℝ in Metric.ball 0 2, ‖x‖ₑ ^ (-u)) *
        (Measure.pi (fun j => sliceMeasure (Q (e.succAbove j)))) univ := by
  classical
  let G (z : ∀ i, Q i) := branch F r d (fun i => z i)
  let f (z : ∀ i, Q i) := project (G z) ω-project (G z) τ
  have hgm (a : Letter O (Fin (n+1))) : Measurable fun p : (∀ i, Q i) × unitInterval => G p.1 a p.2 := by
    cases a with
    | old i => exact (hFm i).comp measurable_snd
    | reset => exact (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).add_const d
    | tag i =>
      exact ((measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).add_const d).add
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  have hfm : Measurable f :=
    (measurable_project_at_on G hgm hg hb hb' ω).sub (measurable_project_at_on G hgm hg hb hb' τ)
  simp_rw [edist_eq_enorm_sub]
  apply piBox_integral Q hQ e f hfm
  · intro z
    have hx := project_mem (hg z) hb hb' ω
    have hy := project_mem (hg z) hb hb' τ
    change |project (G z) ω - project (G z) τ - 0| < 2
    rw [sub_zero, abs_lt]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · intro θ
    let fθ (t : ℝ) := if ht : t ∈ Q e then f (e.insertNth (α := fun i => Q i) ⟨t,ht⟩ θ) else 0
    have hs (s : ℝ) (hs : s ∈ Q e) (t : ℝ) (ht : t ∈ Q e) (hst : s ≤ t) :
        (1-2*r/(1-r))*(t-s) ≤ fθ t - fθ s := by
      let z : ∀ i, Q i := e.insertNth (α := fun i => Q i) (⟨s,hs⟩ : Q e) θ
      let z' : ∀ i, Q i := e.insertNth (α := fun i => Q i) (⟨t,ht⟩ : Q e) θ
      have hval : (↑(z e) : ℝ) = s := by simp [z]
      have hval' : (↑(z' e) : ℝ) = t := by simp [z']
      have hoth (i) (hi : i ≠ e) : (z i : ℝ) = (z' i : ℝ) := by
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
        simp [z,z']
      have H := tag_discrepancy_slope F hr (by linarith) hb hb' e
        (z := fun i => (z i : ℝ)) (z' := fun i => (z' i : ℝ))
        (by simpa only [hval,hval'] using hst) hoth (hg z) (hg z') ω τ hω hτ
      simpa only [hval, hval', fθ, dite_eq_left ht, dite_eq_left hs, f, G, z, z'] using H
    have H := antilipschitz_of_slope (Q := Q e) (f := fθ)
      (c := ⟨1-2*r/(1-r), (firstDiscrepancy_slope_pos hr3).le⟩)
      (firstDiscrepancy_slope_pos hr3) hs
    have hfun : (fun x : Q e => fθ x) = (fun x : Q e => f (e.insertNth x θ)) := by
      funext ⟨x,hx⟩
      simp [fθ,hx]
    rw [hfun] at H
    exact H

end SmoothDimensionDrop.BlockGeometry
