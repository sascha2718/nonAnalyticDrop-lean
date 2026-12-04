module

public import SmoothDimensionDrop.IntervalGeometry
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-! The pressure function `t ↦ P(t)` of a finite system of `C¹` branches of `I`: existence of
the pressure, strict monotonicity, zeros, and criteria for its sign.

Write `Z_n(t) = ∑_{|w| = n} ‖f_w'‖_∞ ^ t`, where `‖f_w'‖_∞` is the secant Lipschitz constant
`intervalLip (wordMap f w)`. Uniform bounds for the letters give constants
`0 < a ≤ b < 1` with `a ^ |w| ≤ ‖f_w'‖_∞ ≤ b ^ |w|`. Composition of secant bounds gives
`‖f_{uw}'‖_∞ ≤ ‖f_u'‖_∞ ‖f_w'‖_∞`, so `log Z_n(t)` is subadditive for `t ≥ 0` and the pressure
exists by Fekete's lemma. Comparing the terms of `Z_n(t)` and `Z_n(t')` gives
`P(t) + (t' - t) log a ≤ P(t') ≤ P(t) + (t' - t) log b` for `t ≤ t'`, so the pressure is
strictly decreasing and Lipschitz on `[0, ∞)`. -/

namespace SmoothDimensionDrop

open Set Filter Topology

variable {ι : Type*} {f : ι → ℝ → ℝ}

namespace PressureFunction

open IntervalGeometry

/-! ### Partition sums -/

variable [Fintype ι]

/-- The partition sum `Z_n(t) = ∑_{|w| = n} ‖f_w'‖_∞ ^ t`. -/
noncomputable def partition (f : ι → ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t

variable [Nonempty ι]

/-- The partition sums are positive. -/
theorem partition_pos (hf : ∀ i, C1Branch (f i)) (t : ℝ) (n : ℕ) :
    0 < partition f t n :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (intervalLip_pos hf _) t) Finset.univ_nonempty

/-- Partition sums of at most linear growth give nonpositive pressure. -/
theorem nonpos_of_partition_le_linear (hf : ∀ i, C1Branch (f i)) {t p C : ℝ}
    (h : IntervalPressure f t p) (hC : ∀ n : ℕ, partition f t n ≤ C * (n + 1)) : p ≤ 0 := by
  have hC0 : 0 < C := by simpa using (partition_pos hf t 0).trans_le (hC 0)
  have hlim : Tendsto (fun n : ℕ => Real.log C / n + Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat _).add
      (((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr fun n => by
          simp)
  refine le_of_tendsto_of_tendsto h hlim (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← add_div, ← Real.log_mul hC0.ne' (by positivity)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (partition_pos hf t n) (hC n)) n.cast_nonneg

/-! ### Existence of the pressure -/

/-- For `t ≥ 0` the sequence `log Z_n(t)` is subadditive, since `Z_{m+n}(t) ≤ Z_m(t) Z_n(t)`. -/
theorem subadditive_log_partition (hf : ∀ i, C1Branch (f i)) {t : ℝ} (ht : 0 ≤ t) :
    Subadditive fun n => Real.log (partition f t n) := by
  intro m n
  rw [← Real.log_mul (partition_pos hf t m).ne' (partition_pos hf t n).ne']
  refine Real.log_le_log (partition_pos hf t _) ?_
  rw [partition, partition, partition, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv m n).sum_comp]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [show Fin.appendEquiv m n p = Fin.append p.1 p.2 from rfl, List.ofFn_fin_append,
    ← Real.mul_rpow (intervalLip_nonneg _) (intervalLip_nonneg _)]
  exact Real.rpow_le_rpow (intervalLip_nonneg _) (intervalLip_append_le hf _ _) ht

/-- For `t ≥ 0` the quotients `log Z_n(t) / n` are bounded below by `t log a`. -/
theorem bddBelow_log_partition (hf : ∀ i, C1Branch (f i)) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (range fun n : ℕ => Real.log (partition f t n) / n) := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨t * Real.log a, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ha.le (hab.trans hb1.le))
  have h : (a ^ n) ^ t ≤ intervalLip (wordMap f (List.ofFn fun _ : Fin n => i)) ^ t :=
    Real.rpow_le_rpow (by positivity) (by simpa using (hw (List.ofFn fun _ : Fin n => i)).1) ht
  replace h := Real.log_le_log (by positivity) (h.trans (Finset.single_le_sum
    (f := fun w : Fin n → ι => intervalLip (wordMap f (List.ofFn w)) ^ t)
    (fun w _ => Real.rpow_nonneg (intervalLip_nonneg _) t) (Finset.mem_univ _)))
  rw [Real.log_rpow (by positivity), Real.log_pow] at h
  dsimp only [partition]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The pressure exists at every nonnegative exponent. -/
theorem exists_pressure (hf : ∀ i, C1Branch (f i)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ p : ℝ, IntervalPressure f t p :=
  ⟨_, (subadditive_log_partition hf ht).tendsto_lim (bddBelow_log_partition hf ht)⟩

/-! ### Monotonicity and zeros -/

/-- Comparison of two pressures: if `‖f_w'‖ ^ (t' - t) ≤ (c ^ |w|) ^ (t' - t)` for every word
`w`, then `P(t') ≤ P(t) + (t' - t) log c`. -/
theorem pressure_le_add (hf : ∀ i, C1Branch (f i)) {c t t' p p' : ℝ} (hc : 0 < c)
    (hw : ∀ w : List ι, intervalLip (wordMap f w) ^ (t' - t) ≤ (c ^ w.length) ^ (t' - t))
    (h : IntervalPressure f t p) (h' : IntervalPressure f t' p') :
    p' ≤ p + (t' - t) * Real.log c := by
  refine le_of_tendsto_of_tendsto h' (h.add_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hZ : partition f t' n ≤ (c ^ n) ^ (t' - t) * partition f t n := by
    rw [partition, partition, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hL := intervalLip_pos hf (List.ofFn w)
    have := mul_le_mul_of_nonneg_right (hw (List.ofFn w)) (Real.rpow_nonneg hL.le t)
    rwa [← Real.rpow_add hL, sub_add_cancel, List.length_ofFn] at this
  have := Real.log_le_log (partition_pos hf t' n) hZ
  rw [Real.log_mul (by positivity) (partition_pos hf t n).ne', Real.log_rpow (by positivity),
    Real.log_pow] at this
  rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  unfold partition at this
  linarith

/-- The pressure is strictly decreasing. -/
theorem pressure_strictAnti (hf : ∀ i, C1Branch (f i)) {t t' p p' : ℝ}
    (htt' : t < t') (h : IntervalPressure f t p) (h' : IntervalPressure f t' p') :
    p' < p := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  have hb := ha.trans_le hab
  have := pressure_le_add hf hb
    (fun w => Real.rpow_le_rpow (intervalLip_pos hf w).le (hw w).2 (sub_nonneg.2 htt'.le)) h h'
  linarith [mul_neg_of_pos_of_neg (sub_pos.2 htt') (Real.log_neg hb hb1)]

/-- The pressure has a zero between a positive and a negative value: the limit of
`log Z_n(t) / n` is Lipschitz in `t ≥ 0`. -/
theorem exists_zero_between (hf : ∀ i, C1Branch (f i)) {t₁ t₂ p₁ p₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂) (h₁ : IntervalPressure f t₁ p₁) (h₂ : IntervalPressure f t₂ p₂)
    (hp₁ : 0 < p₁) (hp₂ : p₂ < 0) : ∃ t : ℝ, t₁ < t ∧ t < t₂ ∧ IntervalPressure f t 0 := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  let P : ℝ → ℝ := fun t => limUnder atTop fun n : ℕ => Real.log (partition f t n) / n
  have hP {t : ℝ} (ht : t ∈ Icc t₁ t₂) : IntervalPressure f t (P t) := by
    obtain ⟨p, hp⟩ := exists_pressure hf (ht₁.trans ht.1)
    rwa [show P t = p from hp.limUnder_eq]
  have hcont : ContinuousOn P (Icc t₁ t₂) := by
    refine (LipschitzOnWith.of_le_add_mul' (-Real.log a) fun t ht t' ht' => ?_).continuousOn
    rcases lt_or_ge t' t with htt' | htt'
    · nlinarith [pressure_strictAnti hf htt' (hP ht') (hP ht), dist_nonneg (x := t) (y := t'),
        Real.log_nonpos ha.le (hab.trans hb1.le)]
    · have := pressure_le_add hf ha (fun w => Real.rpow_le_rpow_of_nonpos (pow_pos ha _) (hw w).1
        (sub_nonpos.2 htt')) (hP ht') (hP ht)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 htt')]
      linarith
  obtain ⟨t, ht, hPt⟩ := intermediate_value_Ioo' h12.le hcont
    ⟨(show P t₂ = p₂ from h₂.limUnder_eq) ▸ hp₂, (show P t₁ = p₁ from h₁.limUnder_eq) ▸ hp₁⟩
  exact ⟨t, ht.1, ht.2, hPt ▸ hP (Ioo_subset_Icc_self ht)⟩

/-! ### The sign of the pressure -/

/-- A partition sum below one at some level forces negative pressure. -/
theorem neg_of_partition_lt_one (hf : ∀ i, C1Branch (f i)) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (hk : partition f t k < 1) : ∃ p : ℝ, p < 0 ∧ IntervalPressure f t p := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h := pow_le_intervalLip_wordMap hf zero_le_one (w := []) (by simp)
    simp [partition] at hk h
    exact hk.not_ge (Real.one_le_rpow h ht)
  have hs := subadditive_log_partition hf ht
  exact ⟨hs.lim, (hs.lim_le_div (bddBelow_log_partition hf ht) hk0).trans_lt
    (div_neg_of_neg_of_pos (Real.log_neg (partition_pos hf t k) hk) (by positivity)),
    hs.tendsto_lim (bddBelow_log_partition hf ht)⟩

end PressureFunction

end SmoothDimensionDrop
