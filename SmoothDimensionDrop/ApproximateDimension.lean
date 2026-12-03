module

public import SmoothDimensionDrop.SelfConformalExtension
public import SmoothDimensionDrop.Reindex
public import SmoothDimensionDrop.Marker
public import SmoothDimensionDrop.Implicit

@[expose] public section

/-! Corollary 1.3: Theorem 1.2 applied to a linear Cantor set of dimension `s`. -/

namespace SmoothDimensionDrop.ApproximateDimension

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff

section Cantor

variable {lam : ℝ}

/-- The offsets `0` and `1 - λ` of the two branches of the linear Cantor system. -/
noncomputable def cantorOffset (lam : ℝ) : Fin 2 → ℝ := ![0, 1 - lam]

/-- The linear Cantor system `x ↦ λ x` and `x ↦ λ x + 1 - λ`. -/
noncomputable def cantorMap (lam : ℝ) (i : Fin 2) : ℝ → ℝ :=
  fun x => lam * x + cantorOffset lam i

/-- Both offsets lie in `[0, 1 - λ]`. -/
theorem cantorOffset_mem (hlam : lam < 1) (i : Fin 2) :
    cantorOffset lam i ∈ Icc 0 (1 - lam) := by
  fin_cases i
  · exact ⟨le_rfl, by simp only [cantorOffset]; norm_num; linarith⟩
  · exact ⟨by simp only [cantorOffset]; norm_num; linarith, by simp [cantorOffset]⟩

/-- Both branches map `I` into `I`. -/
theorem cantorMap_mapsTo (hlam0 : 0 < lam) (hlam1 : lam < 1) (i : Fin 2) :
    MapsTo (cantorMap lam i) I I := by
  rintro x ⟨hx0, hx1⟩
  obtain ⟨h0, h1⟩ := cantorOffset_mem hlam1 i
  simp only [cantorMap]
  constructor <;> nlinarith

/-- Both branches are regular branches with Hölder exponent `1`. -/
theorem cantorMap_regular (hlam0 : 0 < lam) (hlam1 : lam < 1) (i : Fin 2) :
    RegularBranch 1 (cantorMap lam i) :=
  Marker.affine_regular hlam0 hlam1 (cantorMap_mapsTo hlam0 hlam1 i)

/-- Both branches are smooth on the line. -/
theorem cantorMap_contDiff (i : Fin 2) : ContDiff ℝ ∞ (cantorMap lam i) := by
  unfold cantorMap
  fun_prop

/-- The word maps of the linear Cantor system are smooth on the line. -/
theorem wordMap_cantorMap_contDiff (w : List (Fin 2)) :
    ContDiff ℝ ∞ (wordMap (cantorMap lam) w) := by
  induction w with
  | nil => exact contDiff_id
  | cons i w ih => exact (cantorMap_contDiff i).comp ih

/-- A word map of length `n` of the linear Cantor system multiplies distances by `λ ^ n`. -/
theorem wordMap_cantorMap_sub (w : List (Fin 2)) (x y : ℝ) :
    wordMap (cantorMap lam) w x - wordMap (cantorMap lam) w y = lam ^ w.length * (x - y) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [wordMap_cons, Function.comp_apply, cantorMap, List.length_cons, pow_succ]
    linear_combination lam * ih

/-- Points of `I` in the two first-level images are at distance at least `1 - 2 λ`. -/
theorem cantorMap_separated (hlam0 : 0 < lam) {i j : Fin 2} (hij : i ≠ j)
    {y z : ℝ} (hy : y ∈ I) (hz : z ∈ I) :
    1 - 2 * lam ≤ |cantorMap lam i y - cantorMap lam j z| := by
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine le_trans ?_ (neg_le_abs _)
    simp only [cantorMap, cantorOffset]
    norm_num
    nlinarith
  · refine le_trans ?_ (le_abs_self _)
    simp only [cantorMap, cantorOffset]
    norm_num
    nlinarith
  · exact absurd rfl hij

/-- The linear Cantor system with `2 λ ^ s = 1` is strongly separated. -/
theorem cantorMap_strongSeparation (hlam0 : 0 < lam) (hlam : 2 * lam < 1) {K : Set ℝ}
    (hK : IsAttractor (cantorMap lam) K) : StrongSeparation (cantorMap lam) K := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
  have h := cantorMap_separated hlam0 hij (hK.subset_I hy) (hK.subset_I hz)
  rw [hzy, sub_self, abs_zero] at h
  linarith

/-- Lower bound: the attractor has positive `s`-dimensional Hausdorff measure when
`2 λ ^ s = 1`. -/
theorem cantor_hausdorffMeasure_ne_zero {s : ℝ} (hs : 0 < s) (hlam0 : 0 < lam)
    (hlam : 2 * lam < 1) (hlams : lam ^ s = 1 / 2) {K : Set ℝ}
    (hK : IsAttractor (cantorMap lam) K) : μH[s] K ≠ 0 := by
  have hst : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  have h := Implicit.hausdorffMeasure_ne_zero (t := s.toNNReal) (g := cantorMap lam)
    hK.isCompact hK.nonempty hlam0 (by linarith) (by linarith : 0 < 1 - 2 * lam)
    (Real.toNNReal_pos.mpr hs) (by rw [hst, hlams]; simp)
    (fun i x hx => hK.wordMap_mem [i] hx) ?_
    (fun i j hij y hy z hz => cantorMap_separated hlam0 hij (hK.subset_I hy) (hK.subset_I hz))
  · rwa [hst] at h
  · intro i y _ z _
    rw [show cantorMap lam i y - cantorMap lam i z = lam * (y - z) by
      simp only [cantorMap]; ring, abs_mul, abs_of_pos hlam0]

/-- Upper bound: the cylinders of generation `n` cover the attractor with total
`s`-cost `2 ^ n (λ ^ n) ^ s = 1` when `2 λ ^ s = 1`. -/
theorem cantor_hausdorffMeasure_le_one {s : ℝ} (hs : 0 < s) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hlams : lam ^ s = 1 / 2) {K : Set ℝ}
    (hK : IsAttractor (cantorMap lam) K) : μH[s] K ≤ 1 := by
  set U : ∀ n : ℕ, (Fin n → Fin 2) → Set ℝ :=
    fun n w => wordMap (cantorMap lam) (List.ofFn w) '' I
  have hdiam (n : ℕ) (w : Fin n → Fin 2) :
      Metric.ediam (U n w) ≤ ENNReal.ofReal (lam ^ n) := by
    apply Metric.ediam_le_of_forall_dist_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Real.dist_eq, wordMap_cantorMap_sub, List.length_ofFn, abs_mul,
      abs_of_pos (pow_pos hlam0 n)]
    have hxy : |x - y| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    exact mul_le_of_le_one_right (pow_pos hlam0 n).le hxy
  have hcov (n : ℕ) : K ⊆ ⋃ w, U n w := by
    intro x hx
    obtain ⟨w, hw, y, hy, rfl⟩ := hK.exists_word n hx
    subst hw
    exact mem_iUnion.2 ⟨w.get, y, hK.subset_I hy, by rw [List.ofFn_get]⟩
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (lam ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1)
  have hcost (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((lam ^ n) ^ s) = 1 := by
    rw [← Real.rpow_pow_comm hlam0.le, hlams, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow, ← mul_pow]
    norm_num
  have hsum (n : ℕ) : ∑ w, Metric.ediam (U n w) ^ s ≤ 1 := by
    calc ∑ w, Metric.ediam (U n w) ^ s
        ≤ ∑ _w : Fin n → Fin 2, ENNReal.ofReal (lam ^ n) ^ s :=
          Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hdiam n w) hs.le
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
            hcost]
  calc μH[s] K ≤ liminf (fun n => ∑ w, Metric.ediam (U n w) ^ s) atTop :=
        Measure.hausdorffMeasure_le_liminf_sum (ι := fun n => Fin n → Fin 2) s K _ hr U
          (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
    _ ≤ 1 := liminf_le_of_frequently_le' (Frequently.of_forall hsum)

/-- The attractor of the linear Cantor system with `2 λ ^ s = 1` has Hausdorff
dimension `s`. -/
theorem dimH_cantor_attractor {s : ℝ} (hs : 0 < s) (hlam0 : 0 < lam) (hlam : 2 * lam < 1)
    (hlams : lam ^ s = 1 / 2) {K : Set ℝ} (hK : IsAttractor (cantorMap lam) K) :
    dimH K = ENNReal.ofReal s := by
  have hst : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  apply le_antisymm
  · refine dimH_le_of_hausdorffMeasure_ne_top (d := s.toNNReal) ?_
    rw [hst]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (cantor_hausdorffMeasure_le_one hs hlam0 (by linarith) hlams hK)
  · refine le_dimH_of_hausdorffMeasure_ne_zero (d := s.toNNReal) ?_
    rw [hst]
    exact cantor_hausdorffMeasure_ne_zero hs hlam0 hlam hlams hK

end Cantor

/-- Corollary 1.3. For `0 < s < 1`, `t₀ > s` and `ε > 0` there is a finite system of smooth
contractions of `I` with nonvanishing derivatives and no exact overlaps whose attractor has
Hausdorff dimension in `(s, s + ε)` and whose pressure vanishes at a point of
`(t₀, t₀ + ε)`. -/
theorem approximate_dimension (s t₀ ε : ℝ) (hs : 0 < s) (hs₁ : s < 1) (ht₀ : s < t₀)
    (hε : 0 < ε) :
    ∃ (N : ℕ) (f : Fin N → ℝ → ℝ) (K : Set ℝ) (t p : ℝ),
      (∀ i, RegularBranch 1 (f i)) ∧ (∀ i, ContDiffOn ℝ ∞ (f i) I) ∧
      IsAttractor f K ∧ ¬ HasExactOverlap f K ∧
      dimH K = ENNReal.ofReal t ∧ s < t ∧ t < s + ε ∧
      t₀ < p ∧ p < t₀ + ε ∧ IntervalPressure f p 0 := by
  -- The linear Cantor system of dimension `s`.
  set lam : ℝ := (1 / 2) ^ (1 / s) with hlam_def
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlams : lam ^ s = 1 / 2 := by
    rw [hlam_def, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hs.ne', Real.rpow_one]
  have hlam : 2 * lam < 1 := by
    have h : lam < (1 / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (one_lt_one_div hs hs₁)
    rw [Real.rpow_one] at h
    linarith
  have hc (i : Fin 2) : RegularBranch 1 (cantorMap lam i) :=
    cantorMap_regular hlam0 (by linarith) i
  obtain ⟨K', hK'⟩ := ExtensionGeometry.exists_attractor hc
  -- Theorem 1.2.
  obtain ⟨M, g, v, K, t, p, hg, hK, -, hno, hdimK, hst, htr, -, hp, hp', hP, -, hb⟩ :=
    SelfConformalExtension.dimension_drop_extension 1 one_pos le_rfl (cantorMap lam) hc K' hK'
      (cantorMap_strongSeparation hlam0 hlam hK') s t₀ ε hs hs₁
      (dimH_cantor_attractor hs hlam0 hlam hlams hK') ht₀ hε
  -- Relabel the extended system by `Fin (2 + M)`.
  let F := Sum.elim (cantorMap lam) g
  let e : Fin (2 + M) ≃ Fin 2 ⊕ Fin M := finSumFinEquiv.symm
  have hreg (j : Fin 2 ⊕ Fin M) : RegularBranch 1 (F j) := by
    cases j with
    | inl i => exact hc i
    | inr j => exact hg j
  have hF (j : Fin 2 ⊕ Fin M) : ContDiffOn ℝ ∞ (F j) I := by
    cases j with
    | inl i => exact (cantorMap_contDiff i).contDiffOn
    | inr j =>
      obtain ⟨b, hb, -, hgb⟩ := hb j
      exact ((wordMap_cantorMap_contDiff v).add hb).contDiffOn.congr hgb
  exact ⟨_, F ∘ e, K, t, p, fun i => hreg (e i), fun i => hF (e i),
    (Reindex.isAttractor_comp_equiv_iff F e).mpr hK,
    fun h => hno ((Reindex.hasExactOverlap_comp_equiv_iff F e).mp h), hdimK, hst,
    htr.trans_le (min_le_left _ _), hp, hp', (Reindex.intervalPressure_comp_equiv_iff F e).mpr hP⟩

end SmoothDimensionDrop.ApproximateDimension
