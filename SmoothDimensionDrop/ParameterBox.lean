module

public import SmoothDimensionDrop.RecordedBlockSelection

@[expose] public section

/-! # Choosing translation parameters under finitely many smoothness constraints -/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- The intrinsic product of coordinate interval measures is precisely ambient
Lebesgue measure restricted to the corresponding box. -/
theorem boxMeasure_map {E : Type*} [Fintype E] (Q : E → Set ℝ) :
    (Measure.pi (fun i => sliceMeasure (Q i))).map (fun z i => (z i : ℝ)) =
      volume.restrict (univ.pi Q) := by
  have : ∀ i, SigmaFinite ((sliceMeasure (Q i)).map Subtype.val) := by
    intro i
    rw [sliceMeasure_map]
    infer_instance
  rw [Measure.pi_map_pi (fun i => measurable_subtype_coe.aemeasurable)]
  simp_rw [sliceMeasure_map]
  exact (Measure.restrict_pi_pi (fun _ : E => (volume : Measure ℝ)) Q).symm

/-- A one-sided parameter box of positive volume fits inside every prescribed
neighbourhood. Its whole closure remains inside, and its coordinates strictly
increase from the frozen coefficients in the open box. -/
theorem positive_subbox {E : Type*} [Fintype E] (z₀ : E → ℝ) {U : Set (E → ℝ)}
    (hU : U ∈ 𝓝 z₀) : ∃ δ : ℝ, 0 < δ ∧
      (univ.pi (fun i => Icc (z₀ i) (z₀ i+δ))) ⊆ U ∧
      0 < volume (univ.pi (fun i => Ioo (z₀ i) (z₀ i+δ))) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε/2,half_pos hε,?_,?_⟩
  · intro z hz
    apply hball
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (dist_pi_le_iff (half_pos hε).le).mpr
    intro i
    have H := hz i (mem_univ _)
    change |z i-z₀ i| ≤ ε/2
    rw [abs_of_nonneg (sub_nonneg.mpr H.1)]
    linarith [H.2]
  · rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- Small parameter changes give uniform smallness through a prescribed finite
derivative order for every copy, even when all previous coefficients vary. -/
theorem eventually_small_Ck {E A : Type*} [Fintype E] [Finite A] (z₀ : E → ℝ)
    (χ : A → E → ℝ → ℝ) (hs : ∀ a i, ContDiff ℝ ∞ (χ a i))
    (hc : ∀ a i, HasCompactSupport (χ a i)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ a (j : ℕ), j ≤ k → ∀ x : ℝ,
      |iteratedDeriv j (fun t => ∑ i, (z i-z₀ i)*χ a i t) x| < ε := by
  classical
  choose M hM hb using fun a i => (hc a i).exists_bound_iteratedFDeriv (hs a i) k
  have hsmall (a : A) : ∀ᶠ z in 𝓝 z₀, ∑ i, |z i-z₀ i| * M a i < ε := by
    have H : Continuous fun z : E → ℝ => ∑ i, |z i-z₀ i| * M a i := by fun_prop
    exact H.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [Filter.eventually_all.mpr hsmall] with z hz a j hj x
  rw [iteratedDeriv_fun_sum (f := fun i t => (z i-z₀ i)*χ a i t)
    (fun i _ => (contDiff_const.mul ((hs a i).of_le (by simp))).contDiffAt)]
  simp_rw [iteratedDeriv_const_mul_field]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  simp_rw [abs_mul]
  apply lt_of_le_of_lt ?_ (hz a)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hb a i j hj x

/-- An almost-everywhere property of the intrinsic product provides an actual
choice of translation vector whenever the ambient box has positive volume. -/
theorem exists_parameter {E : Type*} [Fintype E] (Q : E → Set ℝ)
    (hQ : 0 < volume (univ.pi Q)) {p : (∀ i, Q i) → Prop}
    (h : ∀ᵐ z ∂Measure.pi (fun i => sliceMeasure (Q i)), p z) : ∃ z, p z := by
  let μ := Measure.pi (fun i => sliceMeasure (Q i))
  have hm : Measurable (fun (z : ∀ i, Q i) i => (z i : ℝ)) :=
    Measurable.of_eval fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hμ : 0 < μ univ := by
    have H := congrArg (fun ν : Measure (E → ℝ) => ν univ) (boxMeasure_map Q)
    have heq : μ univ = volume (univ.pi Q) := by
      simpa only [Measure.map_apply hm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using H
    exact heq.symm ▸ hQ
  have : NeZero μ := ⟨fun hzero => hμ.ne' (by simp [hzero])⟩
  exact h.exists

/-- A compact set of points with locally constant observations has one
uniform radius protecting every observation, including at nearby points. -/
theorem uniform_flatness {X Y : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (F : X → Y) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F y = F x) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → ∀ᶠ t in 𝓝 y, F t = F x := by
  let U (x : K) := interior (F ⁻¹' {F x})
  have hcov : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (h x hx)⟩
  obtain ⟨δ,hδ,H⟩ := lebesgue_number_lemma_of_metric hK (fun i => isOpen_interior (s := F ⁻¹' {F (i:K)})) hcov
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  obtain ⟨v,hv⟩ := H x hx
  have hx' : F x = F v := interior_subset (s := F ⁻¹' {F v}) (hv (Metric.mem_ball_self hδ))
  have hy' : y ∈ U v := hv hy
  filter_upwards [isOpen_interior.mem_nhds hy'] with t ht
  exact (show F t = F v from interior_subset (s := F ⁻¹' {F v}) ht).trans hx'.symm

/-- A uniform change of the generators by at most `d` displaces every coded
point by at most `d/(1-b)`. -/
theorem project_perturb {A : Type*} {g h : A → ℝ → ℝ} {b d : ℝ}
    (hg : Contracts g b) (hh : Contracts h b) (hb : 0 ≤ b) (hb' : b < 1) (hd : 0 ≤ d)
    (hu : ∀ a, ∀ x ∈ unitInterval, |h a x-g a x| ≤ d) (seq : ℕ → A) :
    |project h seq - project g seq| ≤ d/(1-b) := by
  have H (n : ℕ) (v : ℕ → A) : |prefixValue h n v 0 - prefixValue g n v 0| ≤ d/(1-b) := by
    induction n generalizing v with
    | zero => simpa [prefixValue] using div_nonneg hd (sub_nonneg.mpr hb'.le)
    | succ n ih =>
      let x := prefixValue g n (shift v) 0
      let y := prefixValue h n (shift v) 0
      have hx : x ∈ unitInterval := prefix_mem hg n _ ⟨le_rfl,zero_le_one⟩
      have hy : y ∈ unitInterval := prefix_mem hh n _ ⟨le_rfl,zero_le_one⟩
      calc
        _ = |(h (v 0) y-h (v 0) x)+(h (v 0) x-g (v 0) x)| := by
          change |h (v 0) y-g (v 0) x| = _; congr 1; ring
        _ ≤ |h (v 0) y-h (v 0) x| + |h (v 0) x-g (v 0) x| := abs_add_le _ _
        _ ≤ b*(d/(1-b))+d := add_le_add ((hh.bound _ _ hy _ hx).trans
          (mul_le_mul_of_nonneg_left (ih (shift v)) hb)) (hu _ _ hx)
        _ = _ := by
          rw [eq_div_iff (by linarith : 1-b≠0),add_mul,mul_assoc,div_mul_cancel₀ _ (by linarith : 1-b≠0)]
          ring
  exact le_of_tendsto' ((tendsto_project hh hb hb' seq).sub (tendsto_project hg hb hb' seq)).abs
    (fun n => H n seq)

end SmoothDimensionDrop.BlockGeometry
