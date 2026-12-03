module

public import SmoothDimensionDrop.ConformalPressure
public import Mathlib.Analysis.Subadditive

@[expose] public section

/-! The pressure function `t ↦ P(t)` of a finite system of bi-Lipschitz contractions of `I`:
existence of the limit, strict monotonicity, zeros, and criteria for its sign.

A bi-Lipschitz contraction `g` of `I` maps `I` to itself and satisfies
`a |x - y| ≤ |g x - g y| ≤ b |x - y|` on `I` for some `0 < a` and `b < 1`. Regular branches and
`C¹` contractions of `I` with derivative bounded away from zero are bi-Lipschitz contractions.

Write `Z_n(t) = ∑_{|w| = n} ‖f_w'‖_∞ ^ t`, where `‖f_w'‖_∞` is the secant Lipschitz constant
`intervalLip (wordMap f w)`. Uniform secant bounds for the letters give constants
`0 < a ≤ b < 1` with `a ^ |w| ≤ ‖f_w'‖_∞ ≤ b ^ |w|`. Composition of secant bounds gives
`‖f_{uw}'‖_∞ ≤ ‖f_u'‖_∞ ‖f_w'‖_∞`, so `log Z_n(t)` is subadditive for `t ≥ 0` and the pressure
exists by Fekete's lemma. Comparing the terms of `Z_n(t)` and `Z_n(t')` gives
`P(t) + (t' - t) log a ≤ P(t') ≤ P(t) + (t' - t) log b` for `t ≤ t'`, so the pressure is
strictly decreasing and Lipschitz on `[0, ∞)`. -/

namespace SmoothDimensionDrop

open Set Filter Topology
open scoped ENNReal

/-- A bi-Lipschitz contraction of `I`: a self-map of `I` with
`a |x - y| ≤ |g x - g y| ≤ b |x - y|` on `I` for some `0 < a` and `b < 1`. -/
def BiLipContraction (g : ℝ → ℝ) : Prop :=
  Set.MapsTo g I I ∧ ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
    ∀ x ∈ I, ∀ y ∈ I, a * |x - y| ≤ |g x - g y| ∧ |g x - g y| ≤ b * |x - y|

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ → ℝ}

namespace PressureFunction

/-- The partition sum `Z_n(t) = ∑_{|w| = n} ‖f_w'‖_∞ ^ t`. -/
noncomputable def partition (f : ι → ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, intervalLip (wordMap f (List.ofFn w)) ^ t

omit [Nonempty ι] in
/-- The pressure is the limit of `log Z_n(t) / n`. -/
theorem intervalPressure_iff {t p : ℝ} :
    IntervalPressure f t p ↔ Tendsto (fun n : ℕ => Real.log (partition f t n) / n) atTop (𝓝 p) :=
  Iff.rfl

private theorem pf_zero_mem : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
private theorem pf_one_mem : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-! ### Lipschitz constants of word maps -/

/-- The secant Lipschitz constant is nonnegative. -/
theorem intervalLip_nonneg (g : ℝ → ℝ) : 0 ≤ intervalLip g := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, y, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A secant bound `|g x - g y| ≤ c |x - y|` on `I` bounds the Lipschitz constant. -/
theorem intervalLip_le_of_secant {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ c * |x - y|) : intervalLip g ≤ c := by
  apply csSup_le
  · exact ⟨_, 0, pf_zero_mem, 1, pf_one_mem, zero_ne_one, rfl⟩
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h _ hx _ hy)

/-- A map with a secant bound `|g x - g y| ≤ c |x - y|` on `I` satisfies
`|g x - g y| ≤ ‖g'‖ |x - y|` on `I`. -/
theorem abs_sub_le_intervalLip_mul {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ c * |x - y|) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |g x - g y| ≤ intervalLip g * |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [← div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  refine le_csSup ⟨c, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
  rintro _ ⟨u, hu, v, hv, huv, rfl⟩
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huv))).mpr (h u hu v hv)

/-- Secant bounds `c |x - y| ≤ |g x - g y| ≤ C |x - y|` on `I` give `c ≤ ‖g'‖`. -/
theorem le_intervalLip_of_secant {g : ℝ → ℝ} {c C : ℝ}
    (hlow : ∀ x ∈ I, ∀ y ∈ I, c * |x - y| ≤ |g x - g y|)
    (hup : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ C * |x - y|) : c ≤ intervalLip g := by
  have h := (hlow 1 pf_one_mem 0 pf_zero_mem).trans
    (abs_sub_le_intervalLip_mul hup pf_one_mem pf_zero_mem)
  simpa using h

/-- The Lipschitz constant of the identity on `I` is one. -/
theorem intervalLip_id : intervalLip id = 1 := by
  refine le_antisymm (intervalLip_le_of_secant fun x _ y _ => by simp) ?_
  have h := IntervalGeometry.lip_bound contDiffOn_id pf_one_mem pf_zero_mem
  simpa using h

/-- A `C¹` map of `I` with `|g'| ≤ c` on `I` satisfies `‖g'‖ ≤ c`. -/
theorem intervalLip_le_of_deriv_le {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {c : ℝ}
    (hc : ∀ x ∈ I, |derivWithin g I x| ≤ c) : intervalLip g ≤ c := by
  apply intervalLip_le_of_secant
  intro x hx y hy
  obtain ⟨z, hz, he⟩ := IntervalGeometry.secant hg hx hy
  rw [he]
  exact mul_le_mul_of_nonneg_right (hc z hz) (abs_nonneg _)

/-- A `C¹` map of `I` with `c ≤ |g'|` on `I` satisfies `c |x - y| ≤ |g x - g y|` on `I`. -/
theorem mul_abs_sub_le_of_le_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {c : ℝ}
    (hc : ∀ x ∈ I, c ≤ |derivWithin g I x|) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    c * |x - y| ≤ |g x - g y| := by
  obtain ⟨z, hz, he⟩ := IntervalGeometry.secant hg hx hy
  rw [he]
  exact mul_le_mul_of_nonneg_right (hc z hz) (abs_nonneg _)

omit [Fintype ι] [Nonempty ι] in
/-- Word maps of bi-Lipschitz contractions map `I` to itself. -/
theorem wordMap_mapsTo_of_biLip (hf : ∀ i, BiLipContraction (f i)) (w : List ι) :
    MapsTo (wordMap f w) I I := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact (hf i).1.comp ih

omit [Fintype ι] [Nonempty ι] in
/-- Letters with `|f_i x - f_i y| ≤ b |x - y|` on `I` give
`|f_w x - f_w y| ≤ b ^ |w| |x - y|` on `I`. -/
theorem abs_wordMap_sub_le_pow_mul (hf : ∀ i, BiLipContraction (f i)) {b : ℝ} (hb : 0 ≤ b)
    (hup : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ b * |x - y|) (w : List ι) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap f w x - wordMap f w y| ≤ b ^ w.length * |x - y| := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, List.length_cons, pow_succ',
      mul_assoc]
    exact (hup i _ (wordMap_mapsTo_of_biLip hf w hx) _ (wordMap_mapsTo_of_biLip hf w hy)).trans
      (mul_le_mul_of_nonneg_left ih hb)

omit [Fintype ι] [Nonempty ι] in
/-- Letters with `c |x - y| ≤ |f_i x - f_i y|` on `I` give
`c ^ |w| |x - y| ≤ |f_w x - f_w y|` on `I`. -/
theorem pow_mul_le_abs_wordMap_sub (hf : ∀ i, BiLipContraction (f i)) {c : ℝ} (hc : 0 ≤ c)
    {w : List ι} (hw : ∀ i ∈ w, ∀ x ∈ I, ∀ y ∈ I, c * |x - y| ≤ |f i x - f i y|) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    c ^ w.length * |x - y| ≤ |wordMap f w x - wordMap f w y| := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, List.length_cons, pow_succ',
      mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun j hj => hw j (by simp [hj])) hc).trans
      (hw i (by simp) _ (wordMap_mapsTo_of_biLip hf w hx) _ (wordMap_mapsTo_of_biLip hf w hy))

omit [Fintype ι] [Nonempty ι] in
/-- Word maps of bi-Lipschitz contractions satisfy `|f_w x - f_w y| ≤ 1 · |x - y|` on `I`. -/
private theorem pf_abs_wordMap_sub_le_one_mul (hf : ∀ i, BiLipContraction (f i)) (w : List ι) :
    ∀ x ∈ I, ∀ y ∈ I, |wordMap f w x - wordMap f w y| ≤ 1 * |x - y| := by
  intro x hx y hy
  have hup : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ 1 * |x - y| := fun i x hx y hy => by
    obtain ⟨-, a, b, -, hb, hab⟩ := hf i
    exact (hab x hx y hy).2.trans (mul_le_mul_of_nonneg_right hb.le (abs_nonneg _))
  simpa using abs_wordMap_sub_le_pow_mul hf zero_le_one hup w hx hy

omit [Fintype ι] [Nonempty ι] in
/-- Letters with `c |x - y| ≤ |f_i x - f_i y|` on `I` give `c ^ |w| ≤ ‖f_w'‖`. -/
theorem pow_le_intervalLip_wordMap (hf : ∀ i, BiLipContraction (f i)) {c : ℝ} (hc : 0 ≤ c)
    {w : List ι} (hw : ∀ i ∈ w, ∀ x ∈ I, ∀ y ∈ I, c * |x - y| ≤ |f i x - f i y|) :
    c ^ w.length ≤ intervalLip (wordMap f w) :=
  le_intervalLip_of_secant (fun _ hx _ hy => pow_mul_le_abs_wordMap_sub hf hc hw hx hy)
    (pf_abs_wordMap_sub_le_one_mul hf w)

/-- Uniform constants `0 < a ≤ b < 1` with `a |x - y| ≤ |f_i x - f_i y| ≤ b |x - y|` on `I`
for every letter. -/
theorem exists_letter_bounds (hf : ∀ i, BiLipContraction (f i)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ i, ∀ x ∈ I, ∀ y ∈ I,
      a * |x - y| ≤ |f i x - f i y| ∧ |f i x - f i y| ≤ b * |x - y| := by
  choose A B hA hB h using fun i => (hf i).2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hai (i : ι) : Finset.univ.inf' Finset.univ_nonempty A ≤ A i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hbi (i : ι) : B i ≤ Finset.univ.sup' Finset.univ_nonempty B :=
    Finset.le_sup' _ (Finset.mem_univ i)
  have hAB : A i₀ ≤ B i₀ := by
    have h₀ := h i₀ 1 pf_one_mem 0 pf_zero_mem
    simpa using h₀.1.trans h₀.2
  refine ⟨_, _, (Finset.lt_inf'_iff _).2 fun i _ => hA i, (hai i₀).trans (hAB.trans (hbi i₀)),
    (Finset.sup'_lt_iff _).2 fun i _ => hB i, fun i x hx y hy => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (hai i) (abs_nonneg _)).trans (h i x hx y hy).1
  · exact (h i x hx y hy).2.trans (mul_le_mul_of_nonneg_right (hbi i) (abs_nonneg _))

/-- Uniform constants `0 < a ≤ b < 1` with `a ^ |w| ≤ ‖f_w'‖ ≤ b ^ |w|` for every word. -/
theorem exists_word_bounds (hf : ∀ i, BiLipContraction (f i)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ w : List ι,
      a ^ w.length ≤ intervalLip (wordMap f w) ∧ intervalLip (wordMap f w) ≤ b ^ w.length := by
  obtain ⟨a, b, ha, hab, hb1, h⟩ := exists_letter_bounds hf
  refine ⟨a, b, ha, hab, hb1, fun w => ⟨pow_le_intervalLip_wordMap hf ha.le
    (fun i _ x hx y hy => (h i x hx y hy).1), ?_⟩⟩
  exact intervalLip_le_of_secant fun x hx y hy => abs_wordMap_sub_le_pow_mul hf
    (ha.le.trans hab) (fun i x hx y hy => (h i x hx y hy).2) w hx hy

/-- The Lipschitz constant of a word map is positive. -/
theorem intervalLip_pos (hf : ∀ i, BiLipContraction (f i)) (w : List ι) :
    0 < intervalLip (wordMap f w) := by
  obtain ⟨a, _, ha, _, _, hw⟩ := exists_word_bounds hf
  exact (pow_pos ha _).trans_le (hw w).1

omit [Fintype ι] [Nonempty ι] in
/-- The Lipschitz constant of a word map is at most one. -/
theorem intervalLip_le_one (hf : ∀ i, BiLipContraction (f i)) (w : List ι) :
    intervalLip (wordMap f w) ≤ 1 :=
  intervalLip_le_of_secant (pf_abs_wordMap_sub_le_one_mul hf w)

omit [Fintype ι] [Nonempty ι] in
/-- The composition bound `‖f_{uw}'‖ ≤ ‖f_u'‖ ‖f_w'‖`. -/
theorem intervalLip_append_le (hf : ∀ i, BiLipContraction (f i)) (u w : List ι) :
    intervalLip (wordMap f (u ++ w)) ≤
      intervalLip (wordMap f u) * intervalLip (wordMap f w) := by
  apply intervalLip_le_of_secant
  intro x hx y hy
  rw [wordMap_append, Function.comp_apply, Function.comp_apply, mul_assoc]
  exact (abs_sub_le_intervalLip_mul (pf_abs_wordMap_sub_le_one_mul hf u)
    (wordMap_mapsTo_of_biLip hf w hx) (wordMap_mapsTo_of_biLip hf w hy)).trans
    (mul_le_mul_of_nonneg_left
      (abs_sub_le_intervalLip_mul (pf_abs_wordMap_sub_le_one_mul hf w) hx hy)
      (intervalLip_nonneg _))

/-! ### Partition sums -/

omit [Nonempty ι] in
/-- The partition sums are nonnegative. -/
theorem partition_nonneg (t : ℝ) (n : ℕ) : 0 ≤ partition f t n :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (intervalLip_nonneg _) t

/-- The partition sums are positive. -/
theorem partition_pos (hf : ∀ i, BiLipContraction (f i)) (t : ℝ) (n : ℕ) :
    0 < partition f t n :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (intervalLip_pos hf _) t) Finset.univ_nonempty

omit [Nonempty ι] in
/-- `Z_0(t) = 1`. -/
theorem partition_zero_length (t : ℝ) : partition f t 0 = 1 := by
  simp [partition, intervalLip_id]

omit [Nonempty ι] in
/-- `Z_n(0) = N ^ n` for `N` letters. -/
theorem partition_zero_exponent (n : ℕ) : partition f 0 n = (Fintype.card ι : ℝ) ^ n := by
  simp [partition]

omit [Nonempty ι] in
/-- Submultiplicativity `Z_{m+n}(t) ≤ Z_m(t) Z_n(t)` for `t ≥ 0`. -/
theorem partition_add_le (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    partition f t (m + n) ≤ partition f t m * partition f t n := by
  rw [partition, partition, partition, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv m n).sum_comp]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [show Fin.appendEquiv m n p = Fin.append p.1 p.2 from rfl, List.ofFn_fin_append,
    ← Real.mul_rpow (intervalLip_nonneg _) (intervalLip_nonneg _)]
  exact Real.rpow_le_rpow (intervalLip_nonneg _) (intervalLip_append_le hf _ _) ht

/-- `Z_n(t') ≤ (b ^ (t' - t)) ^ n Z_n(t)` for `t ≤ t'` when `‖f_w'‖ ≤ b ^ |w|`. -/
theorem partition_le_mul (hf : ∀ i, BiLipContraction (f i)) {b : ℝ} (hb : 0 ≤ b)
    (hup : ∀ w : List ι, intervalLip (wordMap f w) ≤ b ^ w.length) {t t' : ℝ} (htt' : t ≤ t')
    (n : ℕ) : partition f t' n ≤ (b ^ (t' - t)) ^ n * partition f t n := by
  rw [partition, partition, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hL := intervalLip_pos hf (List.ofFn w)
  have h := hup (List.ofFn w)
  rw [List.length_ofFn] at h
  calc intervalLip (wordMap f (List.ofFn w)) ^ t'
      = intervalLip (wordMap f (List.ofFn w)) ^ (t' - t) *
          intervalLip (wordMap f (List.ofFn w)) ^ t := by
        rw [← Real.rpow_add hL, sub_add_cancel]
    _ ≤ (b ^ (t' - t)) ^ n * intervalLip (wordMap f (List.ofFn w)) ^ t := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le t)
        rw [Real.rpow_pow_comm hb]
        exact Real.rpow_le_rpow hL.le h (sub_nonneg.2 htt')

/-- `(a ^ (t' - t)) ^ n Z_n(t) ≤ Z_n(t')` for `t ≤ t'` when `a ^ |w| ≤ ‖f_w'‖`. -/
theorem mul_le_partition (hf : ∀ i, BiLipContraction (f i)) {a : ℝ} (ha : 0 ≤ a)
    (hlow : ∀ w : List ι, a ^ w.length ≤ intervalLip (wordMap f w)) {t t' : ℝ} (htt' : t ≤ t')
    (n : ℕ) : (a ^ (t' - t)) ^ n * partition f t n ≤ partition f t' n := by
  rw [partition, partition, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hL := intervalLip_pos hf (List.ofFn w)
  have h := hlow (List.ofFn w)
  rw [List.length_ofFn] at h
  calc (a ^ (t' - t)) ^ n * intervalLip (wordMap f (List.ofFn w)) ^ t
      ≤ intervalLip (wordMap f (List.ofFn w)) ^ (t' - t) *
          intervalLip (wordMap f (List.ofFn w)) ^ t := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le t)
        rw [Real.rpow_pow_comm ha]
        exact Real.rpow_le_rpow (pow_nonneg ha n) h (sub_nonneg.2 htt')
    _ = intervalLip (wordMap f (List.ofFn w)) ^ t' := by
        rw [← Real.rpow_add hL, sub_add_cancel]

/-- `log Z_n(t') ≤ log Z_n(t) + n (t' - t) log b` for `t ≤ t'` when `‖f_w'‖ ≤ b ^ |w|`. -/
theorem log_partition_le (hf : ∀ i, BiLipContraction (f i)) {b : ℝ} (hb : 0 < b)
    (hup : ∀ w : List ι, intervalLip (wordMap f w) ≤ b ^ w.length) {t t' : ℝ} (htt' : t ≤ t')
    (n : ℕ) :
    Real.log (partition f t' n) ≤ Real.log (partition f t n) + n * ((t' - t) * Real.log b) := by
  have h := Real.log_le_log (partition_pos hf t' n) (partition_le_mul hf hb.le hup htt' n)
  rwa [Real.log_mul (pow_pos (Real.rpow_pos_of_pos hb _) _).ne' (partition_pos hf t n).ne',
    Real.log_pow, Real.log_rpow hb, add_comm] at h

/-- `log Z_n(t) + n (t' - t) log a ≤ log Z_n(t')` for `t ≤ t'` when `a ^ |w| ≤ ‖f_w'‖`. -/
theorem le_log_partition (hf : ∀ i, BiLipContraction (f i)) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ w : List ι, a ^ w.length ≤ intervalLip (wordMap f w)) {t t' : ℝ} (htt' : t ≤ t')
    (n : ℕ) :
    Real.log (partition f t n) + n * ((t' - t) * Real.log a) ≤ Real.log (partition f t' n) := by
  have h := Real.log_le_log (mul_pos (pow_pos (Real.rpow_pos_of_pos ha _) _)
    (partition_pos hf t n)) (mul_le_partition hf ha.le hlow htt' n)
  rwa [Real.log_mul (pow_pos (Real.rpow_pos_of_pos ha _) _).ne' (partition_pos hf t n).ne',
    Real.log_pow, Real.log_rpow ha, add_comm] at h

/-! ### Existence of the pressure -/

/-- For `t ≥ 0` the sequence `log Z_n(t)` is subadditive. -/
theorem subadditive_log_partition (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) :
    Subadditive fun n => Real.log (partition f t n) := by
  intro m n
  rw [← Real.log_mul (partition_pos hf t m).ne' (partition_pos hf t n).ne']
  exact Real.log_le_log (partition_pos hf t _) (partition_add_le hf ht m n)

/-- For `t ≥ 0` the quotients `log Z_n(t) / n` are bounded below. -/
theorem bddBelow_log_partition (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (range fun n : ℕ => Real.log (partition f t n) / n) := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  have hloga : Real.log a ≤ 0 := Real.log_nonpos ha.le (hab.trans hb1.le)
  refine ⟨t * Real.log a, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using mul_nonpos_of_nonneg_of_nonpos ht hloga
  · have h := le_log_partition hf ha (fun w => (hw w).1) ht n
    rw [partition_zero_exponent, Real.log_pow, sub_zero] at h
    have hN : 0 ≤ Real.log (Fintype.card ι) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [le_div_iff₀ (Nat.cast_pos.2 hn)]
    nlinarith [(Nat.cast_pos (α := ℝ)).2 hn]

/-- Fekete's lemma: for `t ≥ 0` the pressure is the limit of the subadditive sequence
`log Z_n(t)`. -/
theorem intervalPressure_lim (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalPressure f t (subadditive_log_partition hf ht).lim :=
  (subadditive_log_partition hf ht).tendsto_lim (bddBelow_log_partition hf ht)

/-- The pressure exists at every nonnegative exponent. -/
theorem exists_pressure (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ p : ℝ, IntervalPressure f t p :=
  ⟨_, intervalPressure_lim hf ht⟩

omit [Nonempty ι] in
/-- The pressure is unique. -/
theorem pressure_unique {t p p' : ℝ} (h : IntervalPressure f t p) (h' : IntervalPressure f t p') :
    p = p' :=
  tendsto_nhds_unique h h'

/-- The pressure is bounded by every quotient `log Z_k(t) / k` with `k ≥ 1`. -/
theorem pressure_le_log_partition_div (hf : ∀ i, BiLipContraction (f i)) {t p : ℝ}
    (ht : 0 ≤ t) (h : IntervalPressure f t p) {k : ℕ} (hk : k ≠ 0) :
    p ≤ Real.log (partition f t k) / k := by
  rw [pressure_unique h (intervalPressure_lim hf ht)]
  exact (subadditive_log_partition hf ht).lim_le_div (bddBelow_log_partition hf ht) hk

/-! ### Monotonicity and continuity -/

/-- Comparison of two pressures: `P(t') ≤ P(t) + (t' - t) log b` for `t ≤ t'` when
`‖f_w'‖ ≤ b ^ |w|`. -/
theorem pressure_le_add (hf : ∀ i, BiLipContraction (f i)) {b : ℝ} (hb : 0 < b)
    (hup : ∀ w : List ι, intervalLip (wordMap f w) ≤ b ^ w.length) {t t' p p' : ℝ}
    (htt' : t ≤ t') (h : IntervalPressure f t p) (h' : IntervalPressure f t' p') :
    p' ≤ p + (t' - t) * Real.log b := by
  rw [intervalPressure_iff] at h h'
  refine le_of_tendsto_of_tendsto h' (h.add_const ((t' - t) * Real.log b)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
  linarith [log_partition_le hf hb hup htt' n]

/-- Comparison of two pressures: `P(t) + (t' - t) log a ≤ P(t')` for `t ≤ t'` when
`a ^ |w| ≤ ‖f_w'‖`. -/
theorem add_le_pressure (hf : ∀ i, BiLipContraction (f i)) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ w : List ι, a ^ w.length ≤ intervalLip (wordMap f w)) {t t' p p' : ℝ}
    (htt' : t ≤ t') (h : IntervalPressure f t p) (h' : IntervalPressure f t' p') :
    p + (t' - t) * Real.log a ≤ p' := by
  rw [intervalPressure_iff] at h h'
  refine le_of_tendsto_of_tendsto (h.add_const ((t' - t) * Real.log a)) h' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
  linarith [le_log_partition hf ha hlow htt' n]

/-- Two-sided comparison of pressures: there are `0 < a ≤ b < 1` with
`(t' - t) log a ≤ P(t') - P(t) ≤ (t' - t) log b` whenever `t ≤ t'`. -/
theorem exists_pressure_sub_bounds (hf : ∀ i, BiLipContraction (f i)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ {t t' p p' : ℝ}, t ≤ t' →
      IntervalPressure f t p → IntervalPressure f t' p' →
        p + (t' - t) * Real.log a ≤ p' ∧ p' ≤ p + (t' - t) * Real.log b := by
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  exact ⟨a, b, ha, hab, hb1, fun htt' h h' =>
    ⟨add_le_pressure hf ha (fun w => (hw w).1) htt' h h',
      pressure_le_add hf (ha.trans_le hab) (fun w => (hw w).2) htt' h h'⟩⟩

/-- The pressure is strictly decreasing. -/
theorem pressure_strictAnti (hf : ∀ i, BiLipContraction (f i)) {t t' p p' : ℝ}
    (htt' : t < t') (h : IntervalPressure f t p) (h' : IntervalPressure f t' p') :
    p' < p := by
  obtain ⟨a, b, ha, hab, hb1, hcmp⟩ := exists_pressure_sub_bounds hf
  have hlogb : Real.log b < 0 := Real.log_neg (ha.trans_le hab) hb1
  have h1 := (hcmp htt'.le h h').2
  nlinarith [sub_pos.2 htt']

/-- The pressure function `t ↦ P(t)`, the limit of `log Z_n(t) / n`. -/
noncomputable def pressureFn (f : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => Real.log (partition f t n) / n

/-- For `t ≥ 0` the pressure function is the pressure at `t`. -/
theorem intervalPressure_pressureFn (hf : ∀ i, BiLipContraction (f i)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalPressure f t (pressureFn f t) := by
  have h := intervalPressure_lim hf ht
  rw [pressureFn, (intervalPressure_iff.mp h).limUnder_eq]
  exact h

/-- The pressure function is Lipschitz, hence continuous, on `[0, ∞)`. -/
theorem continuousOn_pressureFn (hf : ∀ i, BiLipContraction (f i)) :
    ContinuousOn (pressureFn f) (Ici 0) := by
  obtain ⟨a, b, ha, hab, hb1, hcmp⟩ := exists_pressure_sub_bounds hf
  have hloga : Real.log a < 0 := Real.log_neg ha (hab.trans_lt hb1)
  have hlogb : Real.log b < 0 := Real.log_neg (ha.trans_le hab) hb1
  have key : ∀ t t', 0 ≤ t → t ≤ t' →
      dist (pressureFn f t) (pressureFn f t') ≤ -Real.log a * dist t t' := by
    intro t t' ht htt'
    have h := intervalPressure_pressureFn hf ht
    have h' := intervalPressure_pressureFn hf (ht.trans htt')
    have h1 := hcmp htt' h h'
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 htt') hlogb.le
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t, abs_of_nonneg (sub_nonneg.2 htt')]
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (-Real.log a))
    fun t ht t' ht' => ?_).continuousOn
  rw [Real.coe_toNNReal _ (neg_nonneg.2 hloga.le)]
  rcases le_total t t' with h | h
  · exact key t t' ht h
  · rw [dist_comm, dist_comm t]
    exact key t' t ht' h

/-- The pressure has a zero between a positive and a negative value. -/
theorem exists_zero_between (hf : ∀ i, BiLipContraction (f i)) {t₁ t₂ p₁ p₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂) (h₁ : IntervalPressure f t₁ p₁) (h₂ : IntervalPressure f t₂ p₂)
    (hp₁ : 0 < p₁) (hp₂ : p₂ < 0) : ∃ t : ℝ, t₁ < t ∧ t < t₂ ∧ IntervalPressure f t 0 := by
  have hP₁ : pressureFn f t₁ = p₁ := pressure_unique (intervalPressure_pressureFn hf ht₁) h₁
  have hP₂ : pressureFn f t₂ = p₂ :=
    pressure_unique (intervalPressure_pressureFn hf (ht₁.trans h12.le)) h₂
  have hcont : ContinuousOn (pressureFn f) (Icc t₁ t₂) :=
    (continuousOn_pressureFn hf).mono fun x hx => ht₁.trans hx.1
  obtain ⟨t, ht, hPt⟩ := intermediate_value_Ioo' h12.le hcont
    (show (0 : ℝ) ∈ Ioo (pressureFn f t₂) (pressureFn f t₁) by rw [hP₁, hP₂]; exact ⟨hp₂, hp₁⟩)
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [← hPt]
  exact intervalPressure_pressureFn hf (ht₁.trans ht.1.le)

/-! ### The sign of the pressure -/

/-- A partition sum below one at some level forces negative pressure. -/
theorem neg_of_partition_lt_one (hf : ∀ i, BiLipContraction (f i)) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (hk : partition f t k < 1) : ∃ p : ℝ, p < 0 ∧ IntervalPressure f t p := by
  obtain ⟨p, hp⟩ := exists_pressure hf ht
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [partition_zero_length] at hk
    exact lt_irrefl _ hk
  refine ⟨p, ?_, hp⟩
  have hle := pressure_le_log_partition_div hf ht hp hk0
  have hlog : Real.log (partition f t k) < 0 := Real.log_neg (partition_pos hf t k) hk
  have hdiv : Real.log (partition f t k) / k < 0 :=
    div_neg_of_neg_of_pos hlog (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0))
  linarith

/-- Negative pressure makes the partition sums tend to zero. -/
theorem partition_tendsto_zero (hf : ∀ i, BiLipContraction (f i)) {t p : ℝ}
    (h : IntervalPressure f t p) (hp : p < 0) :
    Tendsto (partition f t) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (partition f t n) / n < p / 2 :=
    (intervalPressure_iff.mp h).eventually (gt_mem_nhds (by linarith))
  have hgeo : Tendsto (fun n : ℕ => Real.exp (p / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo
    (Eventually.of_forall fun n => partition_nonneg t n) ?_
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [div_lt_iff₀ hn'] at hn
  rw [← Real.exp_log (partition_pos hf t n), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

/-- `log (n + 1) / n → 0`. -/
private theorem pf_tendsto_log_succ_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp

omit [Nonempty ι] in
/-- Partition sums of at most linear growth give nonpositive pressure. -/
theorem nonpos_of_partition_le_linear {t p C : ℝ} (h : IntervalPressure f t p)
    (hC : ∀ n : ℕ, partition f t n ≤ C * (n + 1)) : p ≤ 0 := by
  set C' := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (n : ℕ) : Real.log (partition f t n) ≤ Real.log C' + Real.log ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hM : 1 ≤ C' * ((n : ℝ) + 1) := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hn1
    rw [← Real.log_mul hC'.ne' (by linarith)]
    rcases (partition_nonneg (f := f) t n).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hM
    · exact Real.log_le_log hpos ((hC n).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have hlim : Tendsto (fun n : ℕ => Real.log C' / n + Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log C')).add pf_tendsto_log_succ_div
  rw [intervalPressure_iff] at h
  refine le_of_tendsto_of_tendsto h hlim (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg n)

/-- Letters of a set `S` with `c |x - y| ≤ |f_i x - f_i y|` on `I`, where
`card S * c ^ t > 1`, force positive pressure. -/
theorem pos_of_lower_bound (hf : ∀ i, BiLipContraction (f i)) {t c : ℝ} (ht : 0 ≤ t)
    (hc : 0 < c) (S : Finset ι)
    (hS : ∀ i ∈ S, ∀ x ∈ I, ∀ y ∈ I, c * |x - y| ≤ |f i x - f i y|)
    (hgt : 1 < (S.card : ℝ) * c ^ t) : ∃ p : ℝ, 0 < p ∧ IntervalPressure f t p := by
  obtain ⟨p, hp⟩ := exists_pressure hf ht
  refine ⟨p, ?_, hp⟩
  set q := (S.card : ℝ) * c ^ t
  have hq : 0 < Real.log q := Real.log_pos hgt
  have hlow (n : ℕ) : q ^ n ≤ partition f t n := by
    classical
    let g : (Fin n → S) → (Fin n → ι) := fun w k => (w k : ι)
    have hg : Function.Injective g := fun w w' he =>
      funext fun k => Subtype.ext (congrFun he k)
    let F : (Fin n → ι) → ℝ := fun v => intervalLip (wordMap f (List.ofFn v)) ^ t
    have hterm (w : Fin n → S) : (c ^ t) ^ n ≤ F (g w) := by
      have hw : ∀ i ∈ List.ofFn (g w), ∀ x ∈ I, ∀ y ∈ I, c * |x - y| ≤ |f i x - f i y| := by
        intro i hi
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hi
        exact hS _ (w k).2
      have h := pow_le_intervalLip_wordMap hf hc.le hw
      rw [List.length_ofFn] at h
      rw [Real.rpow_pow_comm hc.le]
      exact Real.rpow_le_rpow (pow_nonneg hc.le n) h ht
    calc q ^ n = ∑ _w : Fin n → S, (c ^ t) ^ n := by
          simp [q, mul_pow]
      _ ≤ ∑ w : Fin n → S, F (g w) := Finset.sum_le_sum fun w _ => hterm w
      _ = ∑ v ∈ Finset.univ.image g, F v :=
          (Finset.sum_image fun x _ y _ he => hg he).symm
      _ ≤ ∑ v, F v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun v _ _ => Real.rpow_nonneg (intervalLip_nonneg _) t
  have hqp : Real.log q ≤ p := by
    refine ge_of_tendsto hp ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hn', mul_comm, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (zero_lt_one.trans hgt) n) (hlow n)
  linarith

end PressureFunction

/-! ### Bi-Lipschitz contractions -/

/-- A `C¹` contraction of `I` with `c ≤ |g'|` on `I` for some `c > 0` is a bi-Lipschitz
contraction. -/
theorem C1Contraction.biLipContraction {g : ℝ → ℝ} (hg : C1Contraction g) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ I, c ≤ |derivWithin g I x|) : BiLipContraction g :=
  ⟨hg.1, c, intervalLip g, hc, hg.2.2, fun _ hx _ hy =>
    ⟨PressureFunction.mul_abs_sub_le_of_le_deriv hg.2.1 hlow hx hy,
      IntervalGeometry.lip_bound hg.2.1 hx hy⟩⟩

/-- A regular branch is a bi-Lipschitz contraction. -/
theorem RegularBranch.biLipContraction {α : ℝ} {g : ℝ → ℝ} (hg : RegularBranch α g) :
    BiLipContraction g := by
  obtain ⟨a, -, -, ha, -, -, -, -, hlow, -⟩ :=
    IntervalGeometry.generator_bounds (f := fun _ : Unit => g) fun _ => hg
  exact C1Contraction.biLipContraction ⟨hg.1, hg.2.1, hg.2.2.2.1⟩ ha (hlow ())

end SmoothDimensionDrop
