module

public import SmoothDimensionDrop.Reindex
public import SmoothDimensionDrop.SelfConformalExtension

@[expose] public section

/-! Corollary 1.3: Theorem 1.2 applied to a linear Cantor set of dimension `s`. -/

namespace SmoothDimensionDrop.ApproximateDimension

open Set MeasureTheory
open scoped NNReal ContDiff

variable {lam : ℝ}

/-- The linear Cantor system `x ↦ λ x` and `x ↦ λ x + 1 - λ`. -/
noncomputable def cantorMap (lam : ℝ) (i : Fin 2) : ℝ → ℝ :=
  fun x => lam * x + ![0, 1 - lam] i

/-- The word maps of the linear Cantor system are smooth on the line. -/
theorem wordMap_cantorMap_contDiff (w : List (Fin 2)) :
    ContDiff ℝ ∞ (wordMap (cantorMap lam) w) := by
  induction w with
  | nil => exact contDiff_id
  | cons i w ih => exact (by unfold cantorMap; fun_prop : ContDiff ℝ ∞ (cantorMap lam i)).comp ih

/-- A word map of length `n` of the linear Cantor system satisfies `f_w x - f_w 0 = λ ^ n x`. -/
theorem wordMap_cantorMap_sub (w : List (Fin 2)) (x : ℝ) :
    wordMap (cantorMap lam) w x - wordMap (cantorMap lam) w 0 = lam ^ w.length * x := by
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
  fin_cases i <;> fin_cases j <;> simp [cantorMap, le_abs] at hij ⊢ <;>
    first | (left; nlinarith) | (right; nlinarith)

/-- The attractor of the linear Cantor system with `2 λ ^ s = 1` has Hausdorff dimension `s`.
Its `s`-dimensional Hausdorff measure is positive by the separation of the two branches, and
finite since the attractor lies within `λ ^ n` of the `2 ^ n` points `f_w(0)`, `|w| = n`. -/
theorem dimH_cantor_attractor {s : ℝ} (hs : 0 < s) (hlam0 : 0 < lam) (hlam : 2 * lam < 1)
    (hlams : lam ^ s = 1 / 2) {K : Set ℝ} (hK : IsAttractor (cantorMap lam) K) :
    dimH K = ENNReal.ofReal s := by
  have hst : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  have hfin : μH[s] K ≠ ⊤ := by
    refine Covers.hausdorffMeasure_ne_top (C := 1) hs.le ((tendsto_nhdsWithin_iff.2
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le (by linarith), .of_forall fun n =>
        pow_pos hlam0 n⟩).frequently (.of_forall fun n => ?_))
    refine ⟨Finset.univ.image fun w : Fin n → Fin 2 => wordMap (cantorMap lam) (List.ofFn w) 0,
      ?_, fun x hx => ?_⟩
    · calc _ ≤ ((2 ^ n : ℕ) : ℝ) * (lam ^ n) ^ s := by
            gcongr; simpa using Finset.card_image_le (s := Finset.univ (α := Fin n → Fin 2))
        _ = 1 := by rw [← Real.rpow_pow_comm hlam0.le, hlams]; push_cast; rw [← mul_pow]; norm_num
    · obtain ⟨w, rfl, y, hy, rfl⟩ := hK.exists_word n hx
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ w.get), ?_⟩
      rw [List.ofFn_get, wordMap_cantorMap_sub, abs_mul, abs_of_pos (pow_pos hlam0 _)]
      exact mul_le_of_le_one_right (pow_pos hlam0 _).le
        (by simpa using Real.dist_le_of_mem_Icc_01 (hK.subset_I hy) (show (0 : ℝ) ∈ I by simp))
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ (by rw [hst]; exact hfin)
  refine Implicit.hausdorffMeasure_ne_zero (g := cantorMap lam) hK.isCompact hK.nonempty hlam0
    (by linarith) (by linarith : 0 < 1 - 2 * lam) (Real.toNNReal_pos.mpr hs)
    (by rw [hst, hlams]; simp) (fun i x hx => hK.wordMap_mem [i] hx) (fun i y _ z _ => ?_)
    (fun i j hij y hy z hz => cantorMap_separated hlam0 hij (hK.subset_I hy) (hK.subset_I hz))
  rw [show cantorMap lam i y - cantorMap lam i z = lam * (y - z) by simp only [cantorMap]; ring,
    abs_mul, abs_of_pos hlam0]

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
    rw [hlam_def]
    linarith [Real.rpow_lt_self_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (one_lt_one_div hs hs₁)]
  have hc (i : Fin 2) : RegularBranch 1 (cantorMap lam i) :=
    IntervalGeometry.affine_regular hlam0 (by linarith) fun x hx => by
      obtain ⟨hx0, hx1⟩ := hx
      fin_cases i <;> simp <;> constructor <;> nlinarith
  obtain ⟨K', hK'⟩ := IntervalGeometry.exists_attractor hc
  -- Theorem 1.2.
  obtain ⟨M, g, v, K, t, p, hg, hK, -, hno, hdimK, hst, htr, -, hp, hp', hP, -, hb⟩ :=
    SelfConformalExtension.dimension_drop_extension 1 one_pos le_rfl (cantorMap lam) hc K' hK'
      (fun i j hij => disjoint_left.2 fun _ ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ => by
        have h := cantorMap_separated hlam0 hij (hK'.subset_I hy) (hK'.subset_I hz)
        rw [hyx, hzx, sub_self, abs_zero] at h
        linarith)
      s t₀ ε hs hs₁ (dimH_cantor_attractor hs hlam0 hlam hlams hK') ht₀ hε
  -- Relabel the extended system by `Fin (2 + M)`.
  let F := Sum.elim (cantorMap lam) g
  let e : Fin (2 + M) ≃ Fin 2 ⊕ Fin M := finSumFinEquiv.symm
  have hreg : ∀ j, RegularBranch 1 (F j) := Sum.forall.2 ⟨hc, hg⟩
  have hF : ∀ j, ContDiffOn ℝ ∞ (F j) I := Sum.forall.2 ⟨fun i =>
    (wordMap_cantorMap_contDiff [i]).contDiffOn, fun j => by
    obtain ⟨b, hb, -, hgb⟩ := hb j
    exact ((wordMap_cantorMap_contDiff v).add hb).contDiffOn.congr hgb⟩
  exact ⟨_, F ∘ e, K, t, p, fun i => hreg (e i), fun i => hF (e i),
    Reindex.isAttractor_comp_equiv F e hK, mt (Reindex.hasExactOverlap_of_comp_equiv F e) hno,
    hdimK, hst, htr.trans_le (min_le_left _ _), hp, hp', Reindex.intervalPressure_comp_equiv F e hP⟩

end SmoothDimensionDrop.ApproximateDimension
