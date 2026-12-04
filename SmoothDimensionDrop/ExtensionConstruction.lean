module

public import SmoothDimensionDrop.DiagonalExtension
public import SmoothDimensionDrop.FinitePerturbation

@[expose] public section

/-! Smooth maps adjoined to the linear system `x ↦ x/3 + 1/3` give attractors of
prescribed Hausdorff dimension with pressure zero at a prescribed larger exponent. The pressures
are computed from systems with constant sum `∑_i |f_i'| ^ q` on the attractor. -/

namespace SmoothDimensionDrop.ExtensionConstruction

open Filter Topology MeasureTheory
open scoped ContDiff
open BlockGeometry IndexedCopies IntervalGeometry

/-- The new ratio tends to zero while its total weight at a smaller exponent tends
to infinity. In particular all the strict size conditions can be imposed at once. -/
theorem exists_multiplicity {ρ t T η : ℝ} (hρ : ρ < 1) (ht : 0 < t) (htT : t < T) (hη : 0 < η) :
    ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1/12 ∧ r ^ t < η ∧
      ρ + (N+1) * r ^ T = 1 ∧ 1 < ((N : ℝ) + 2) * r ^ t := by
  let A := 1 - ρ
  have hA : 0 < A := sub_pos.mpr hρ
  have hT := ht.trans htT
  let r (n : ℕ) := (A / ((n : ℝ) + 1)) ^ T⁻¹
  have hbase : Tendsto (fun n : ℕ => A / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat A).comp
      (tendsto_add_atTop_nat 1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, Real.zero_rpow (inv_pos.mpr hT).ne'] using hbase.rpow_const (p := T⁻¹)
      (Or.inr (inv_pos.mpr hT).le)
  have hrt : Tendsto (fun n => (r n) ^ t) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ht.ne'] using hr.rpow_const (p := t) (Or.inr ht.le)
  have hgap : 0 < T - t := sub_pos.mpr htT
  have hsmall : Tendsto (fun n => (r n) ^ (T - t)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hgap.ne'] using hr.rpow_const (p := T - t) (Or.inr hgap.le)
  obtain ⟨N, h1, h2, h3⟩ := ((hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/12)).and
    ((hrt.eventually_lt_const hη).and (hsmall.eventually_lt_const hA))).exists
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hrpos : 0 < r N := Real.rpow_pos_of_pos (div_pos hA hN) _
  have he : ((N : ℝ) + 1) * r N ^ T = A := by
    dsimp only [r]
    rw [Real.rpow_inv_rpow (div_pos hA hN).le hT.ne']
    field_simp
  refine ⟨N, r N, hrpos, h1, h2, by rw [he]; dsimp [A]; ring, ?_⟩
  have h3' : (r N) ^ (T-t) < (((N : ℝ) + 1) * (r N) ^ t) * (r N) ^ (T-t) := by
    rw [mul_assoc, ← Real.rpow_add hrpos, show t + (T - t) = T by ring, he]
    exact h3
  have hmain : 1 < ((N : ℝ) + 1) * (r N) ^ t := by
    apply (mul_lt_mul_iff_of_pos_right (Real.rpow_pos_of_pos hrpos (T-t))).mp
    simpa using h3'
  nlinarith [Real.rpow_pos_of_pos hrpos t]

/-- If `∑_i |f_i'| ^ q = λ` on the attractor, the pressure at `q` is `log λ`. -/
theorem of_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ → ℝ} {K : Set ℝ}
    (hf : ∀ i, RegularBranch 1 (f i)) (hK : IsAttractor f K) {q lam : ℝ}
    (hq : 0 ≤ q) (hlam : 0 < lam) (he : ∀ x ∈ K, ∑ i, |derivWithin (f i) I x| ^ q = lam) :
    IntervalPressure f q (Real.log lam) := by
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨D, hD, hcomp⟩ := bounded_distortion one_pos hf
  have hsum (n : ℕ) : ∀ y ∈ K,
      ∑ w : Fin n → ι, |derivWithin (wordMap f (List.ofFn w)) I y| ^ q = lam ^ n := by
    induction n with
    | zero =>
      intro y hy
      simp [derivWithin_id y I (uniqueDiffOn_Icc zero_lt_one y (hK.subset_I hy))]
    | succ n ih =>
      intro y hy
      rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm, pow_succ,
        ← ih y hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, abs_mul, ← Finset.sum_mul,
        word_derivative hf _ _ (hK.subset_I hy), Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        he _ (hK.wordMap_mem _ hy), mul_comm lam]
  have hZ (n : ℕ) : lam ^ n ≤ ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ q ∧
      ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ q ≤ D ^ q * lam ^ n := by
    rw [← hsum n x hx, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun w _ => ?_
    · exact Real.rpow_le_rpow (abs_nonneg _)
        (derivative_le_lip (word_contDiffOn hf _) (hK.subset_I hx)) hq
    · rw [← Real.mul_rpow (by linarith) (abs_nonneg _)]
      exact Real.rpow_le_rpow (intervalLip_nonneg _) (intervalLip_le_of_deriv
        (word_contDiffOn hf _) fun y hy => hcomp _ y hy x (hK.subset_I hx)) hq
  have hlim (c : ℝ) : Tendsto (fun n : ℕ => c / n + Real.log lam) atTop (𝓝 (Real.log lam)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).add_const (Real.log lam)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 0) (hlim (q * Real.log D)) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;>
    rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  · have := Real.log_le_log (by positivity) (hZ n).1
    rw [Real.log_pow] at this
    linarith
  · have := Real.log_le_log ((pow_pos hlam n).trans_le (hZ n).1) (hZ n).2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith), Real.log_pow]
      at this
    linarith


/-- For `0 < t < 1` and `T > t`, smooth maps adjoined to `seed` give a regular system
without exact overlaps whose attractor has Hausdorff dimension `t` and zero
`t`-dimensional Hausdorff measure, and whose pressure vanishes at `T`. -/
theorem exists_extension {t T : ℝ} (ht : 0 < t) (htT : t < T) (ht₁ : t < 1) :
    ∃ (N : ℕ) (f : Letter (Fin N) → ℝ → ℝ) (K : Set ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal t ∧ Measure.hausdorffMeasure t K = 0 ∧ IntervalPressure f T 0 := by
  have hthird (s : ℝ) (hs : 0 < s) : (1/3:ℝ)^s < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hs
  obtain ⟨N,r,hr,hr12,hrt,hwgt,hgrow⟩ := exists_multiplicity
    (hthird T (ht.trans htT)) ht htT (sub_pos.mpr (hthird t ht))
  have hseed (x : ℝ) (hx : x ∈ I) : derivWithin seed I x = 1/3 :=
    IntervalGeometry.derivWithin_affine hx
  have hneg : FiniteStage.Negative (Marker.initial (C := Fin N) r) t := by
    have hG := Marker.effective_regular (C := Fin N) hr hr12
    obtain ⟨K,hK⟩ := IntervalGeometry.exists_attractor hG
    refine ⟨_,Real.log_neg (by positivity) (by linarith : (1/3:ℝ)^t+r^t < 1),?_⟩
    simp only [RecordedPressure.part,Marker.initial_occurs,ite_true]
    exact of_sum_eq hG hK ht.le (by positivity) fun x hx => by
        have h1 : derivWithin ((Marker.initial (C := Fin N) r).effective .old) I x = 1/3 :=
          hseed x (hK.subset_I hx)
        have h2 : derivWithin ((Marker.initial (C := Fin N) r).effective .reset) I x
          = r := IntervalGeometry.derivWithin_affine (hK.subset_I hx)
        rw [sum_letter]; simp only [h1,h2]; simp [abs_of_pos hr]
  obtain ⟨start,hstart⟩ := FiniteStage.initial_stage (C := Fin N) hr hr12 hneg
  obtain ⟨g,K,hreg,hgs,hK,hno,hdim,hμ,hflat⟩ := DiagonalExtension.of_refinement ht hr
    (by linarith) start (fun i x hx => by rw [hstart]; exact IntervalGeometry.derivWithin_affine hx)
    (FinitePerturbation.refinable ht₁ hr hr12 (by rw [Fintype.card_fin]; exact hgrow))
  refine ⟨N,combine g,K,hreg,?_,hK,hno,hdim,hμ,?_⟩
  · rintro (_|_|_)
    exacts [(by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (1/3)*x+1/3).contDiffOn,(hgs _).contDiffOn,
      (hgs _).contDiffOn]
  · simpa using of_sum_eq hreg hK (ht.trans htT).le one_pos fun x hx => by
        rw [sum_letter]
        simp [combine,hseed x (hK.subset_I hx),fun i => hflat i x hx,abs_of_pos hr]
        linarith

end SmoothDimensionDrop.ExtensionConstruction
