module

public import SmoothDimensionDrop.Attractor
public import SmoothDimensionDrop.Covers
public import SmoothDimensionDrop.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-! Maps of the interval `I` and their word maps. Secant Lipschitz constants and derivatives
within `I` (also at the endpoints), affine maps, `C¹` branches, secant and derivative bounds for
word maps, uniform bounds and bounded distortion, small cylinders and Falconer's covering bound,
existence and minimality of the attractor of regular branches, and small positive reals.
Either orientation of the branches is allowed. -/

namespace SmoothDimensionDrop

/-- A `C¹` branch of `I`: a `C¹` contraction of `I` with `a ≤ |g'|` on `I` for some `a > 0`. -/
def C1Branch (g : ℝ → ℝ) : Prop :=
  C1Contraction g ∧ ∃ a : ℝ, 0 < a ∧ ∀ x ∈ I, a ≤ |derivWithin g I x|

/-- A regular branch is a `C¹` branch: its continuous nonvanishing derivative is bounded away
from zero on `I`. -/
theorem RegularBranch.c1Branch {α : ℝ} {g : ℝ → ℝ} (hg : RegularBranch α g) : C1Branch g := by
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (hg.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
  exact ⟨⟨hg.1, hg.2.1, hg.2.2.2.1⟩, _, abs_pos.mpr (hg.2.2.1 z hz), fun x hx => hmin hx⟩

namespace IntervalGeometry

open Set Filter Topology
open scoped ContDiff

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

private theorem zero_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
private theorem one_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-! ### Secant Lipschitz constants and derivatives within `I` -/

/-- The mean value theorem on `I` for derivatives within `I`. -/
theorem secant {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ z ∈ I, |g x - g y| = |derivWithin g I z| * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨z, hz, he⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨z, hz, by simpa only [abs_sub_comm (g y) (g x), abs_sub_comm y x] using he⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨x, hx, by simp⟩
  have hsub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope g (derivWithin g I) hlt
    (hg.continuousOn.mono hsub) (fun p hp => ((hg.differentiableOn one_ne_zero) p
      (hsub (Ioo_subset_Icc_self hp))).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt hp.1) (hp.2.trans_le hy.2)))
  have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hder
  exact ⟨z, hsub (Ioo_subset_Icc_self hz), by
    rw [abs_sub_comm (g x), ← he, abs_mul, abs_sub_comm y]⟩

/-- The secant Lipschitz constant bounds the secants of a map with bounded secant slopes. -/
theorem lip_bound_of_le {g : ℝ → ℝ} {c : ℝ} (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ c * |x - y|)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |g x - g y| ≤ intervalLip g * |x - y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  refine (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp
    (le_csSup ⟨c, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩)
  rintro _ ⟨v, hv, w, hw, hvw, rfl⟩
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hvw))).mpr (h v hv w hw)

/-- The secant Lipschitz constant bounds the secants of a `C¹` map. -/
theorem lip_bound {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |g x - g y| ≤ intervalLip g * |x - y| := by
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine lip_bound_of_le (c := L) (fun v hv w hw => ?_) hx hy
  simpa only [Real.dist_eq] using hL.dist_le_mul v hv w hw

/-- The secant Lipschitz constant is nonnegative. -/
theorem intervalLip_nonneg (g : ℝ → ℝ) : 0 ≤ intervalLip g :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, y, -, -, rfl⟩; positivity)

/-- A secant bound `|g x - g y| ≤ c |x - y|` on `I` bounds the secant Lipschitz constant. -/
theorem intervalLip_le {g : ℝ → ℝ} {c : ℝ} (h : ∀ x ∈ I, ∀ y ∈ I, |g x - g y| ≤ c * |x - y|) :
    intervalLip g ≤ c :=
  csSup_le ⟨_, 0, zero_I, 1, one_I, zero_ne_one, rfl⟩ fun _ ⟨x, hx, y, hy, hxy, he⟩ =>
    he ▸ (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr (h x hx y hy)

/-- A bound `|g'| ≤ c` on `I` bounds the secant Lipschitz constant of a `C¹` map. -/
theorem intervalLip_le_of_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {c : ℝ}
    (hc : ∀ x ∈ I, |derivWithin g I x| ≤ c) : intervalLip g ≤ c :=
  intervalLip_le fun _ hx _ hy => (convex_Icc 0 1).norm_image_sub_le_of_norm_derivWithin_le
    (hg.differentiableOn one_ne_zero) hc hy hx

/-- A lower bound `a ≤ |g'|` on `I` bounds the secants of a `C¹` map from below. -/
theorem le_abs_sub_of_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {a : ℝ}
    (ha : ∀ x ∈ I, a ≤ |derivWithin g I x|) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    a * |x - y| ≤ |g x - g y| := by
  obtain ⟨z, hz, he⟩ := secant hg hx hy
  exact he ▸ mul_le_mul_of_nonneg_right (ha z hz) (abs_nonneg _)

/-- A derivative within `I` is bounded by the secant Lipschitz constant, also at the endpoints
by continuity. -/
theorem derivative_le_lip {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) {x : ℝ} (hx : x ∈ I) :
    |derivWithin g I x| ≤ intervalLip g := by
  have hcl : closure (Ioo (0 : ℝ) 1) = I := closure_Ioo zero_ne_one
  have hi (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : |derivWithin g I y| ≤ intervalLip g := by
    have hmem : I ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    rw [derivWithin_of_mem_nhds hmem, ← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (intervalLip_nonneg g)
    filter_upwards [hmem] with z hz
    simpa only [Real.norm_eq_abs] using lip_bound hg hz (Ioo_subset_Icc_self hy)
  apply le_on_closure hi _ continuousOn_const (hcl ▸ hx)
  rw [hcl]
  exact (hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs

/-- The derivative within `I` of a smooth map is Lipschitz on `I`. -/
theorem exists_derivWithin_lipschitz {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin g I x - derivWithin g I y| ≤ L * |x - y| := by
  obtain ⟨L, hL⟩ := (hg.contDiffOn.derivWithin (m := 1) (uniqueDiffOn_Icc zero_lt_one)
    (by simp)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  exact ⟨L, L.2, fun x hx y hy => by simpa [Real.dist_eq] using hL.dist_le_mul x hx y hy⟩

/-- The derivative of an affine map within `I`. -/
theorem derivWithin_affine {r d x : ℝ} (hx : x ∈ I) :
    derivWithin (fun y : ℝ => r*y+d) I x = r := by
  simpa using (((hasDerivAt_id x).const_mul r).add_const d).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) x hx)

/-- An affine contraction of `I` with positive slope is a regular branch. -/
theorem affine_regular {r d : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hm : MapsTo (fun x : ℝ => r*x+d) I I) : RegularBranch 1 (fun x : ℝ => r*x+d) :=
  ⟨hm,by fun_prop,fun x hx => by rw [derivWithin_affine hx]; exact hr.ne',
    (intervalLip_le fun x _ y _ => by
      rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos hr]).trans_lt hr1,
    0,le_rfl,fun x hx y hy => by simp [derivWithin_affine hx,derivWithin_affine hy]⟩

/-- A continuous function without zeros on `I` has constant sign there, so the distance of
two of its values equals the distance of their absolute values. -/
theorem abs_sub_eq_of_ne_zero {u : ℝ → ℝ} (hu : ContinuousOn u I) (hn : ∀ x ∈ I, u x ≠ 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |u x - u y| = |(|u x| - |u y|)| := by
  rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hu.abs hu (fun z _ => sq_abs (u z))
    fun hz => hn _ hz with h | h
  · rw [show |u x| = u x from h hx, show |u y| = u y from h hy]
  · rw [show |u x| = -u x from h hx, show |u y| = -u y from h hy, neg_sub_neg, abs_sub_comm]

/-- A `C¹` map with nonvanishing derivative on `I` is injective on `I`. -/
theorem injOn_of_deriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I)
    (hd : ∀ x ∈ I, derivWithin g I x ≠ 0) : InjOn g I := by
  intro x hx y hy hxy
  obtain ⟨z, hz, he⟩ := secant hg hx hy
  rw [hxy, sub_self, abs_zero, eq_comm, mul_eq_zero, abs_eq_zero, abs_eq_zero, sub_eq_zero] at he
  exact he.resolve_left (hd z hz)

/-! ### Word maps -/

/-- Word maps of `C¹` contractions of `I` are `C¹` on `I`. -/
theorem contDiffOn_wordMap (hf : ∀ i, C1Contraction (f i)) (w : List ι) :
    ContDiffOn ℝ 1 (wordMap f w) I := by
  induction w with
  | nil => exact contDiffOn_id
  | cons i w ih => exact (hf i).2.1.comp ih (mapsTo_wordMap (fun i => (hf i).1) w)

theorem word_mapsTo (hf : ∀ i, RegularBranch α (f i)) (w : List ι) : MapsTo (wordMap f w) I I :=
  mapsTo_wordMap (fun i => (hf i).1) w

theorem word_contDiffOn (hf : ∀ i, RegularBranch α (f i)) (w : List ι) :
    ContDiffOn ℝ 1 (wordMap f w) I :=
  contDiffOn_wordMap (fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.2.1⟩) w

/-- The chain rule for the concatenation of two words. -/
theorem word_derivative_append (hf : ∀ i, RegularBranch α (f i)) (u w : List ι) {x : ℝ}
    (hx : x ∈ I) : derivWithin (wordMap f (u ++ w)) I x =
      derivWithin (wordMap f u) I (wordMap f w x) * derivWithin (wordMap f w) I x := by
  rw [wordMap_append]
  exact derivWithin_comp x
    ((word_contDiffOn hf u).differentiableOn one_ne_zero _ (word_mapsTo hf w hx))
    ((word_contDiffOn hf w).differentiableOn one_ne_zero _ hx) (word_mapsTo hf w)

/-- The chain rule for a word with a given first letter. -/
theorem word_derivative (hf : ∀ i, RegularBranch α (f i)) (i : ι) (w : List ι)
    {x : ℝ} (hx : x ∈ I) :
    derivWithin (wordMap f (i :: w)) I x =
      derivWithin (f i) I (wordMap f w x) * derivWithin (wordMap f w) I x := by
  simpa using word_derivative_append hf [i] w hx

/-- Word maps of regular branches have nonvanishing derivative on `I`. -/
theorem word_derivative_ne_zero (hf : ∀ i, RegularBranch α (f i)) (w : List ι) {x : ℝ}
    (hx : x ∈ I) : derivWithin (wordMap f w) I x ≠ 0 := by
  induction w with
  | nil => simp [derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
  | cons i w ih =>
    rw [word_derivative hf i w hx]
    exact mul_ne_zero ((hf i).2.2.1 _ (word_mapsTo hf w hx)) ih

/-- Word maps of regular branches are injective on `I`. -/
theorem word_injOn (hf : ∀ i, RegularBranch α (f i)) (w : List ι) : InjOn (wordMap f w) I :=
  injOn_of_deriv (word_contDiffOn hf w) fun _ => word_derivative_ne_zero hf w

/-- Letters with `a ≤ |f_i'|` on `I` give `a ^ |w| ≤ |f_w'|` on `I`. -/
theorem word_derivative_lower (hf : ∀ i, RegularBranch α (f i)) {a : ℝ} (ha : 0 ≤ a)
    (hlow : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|) (w : List ι) {x : ℝ} (hx : x ∈ I) :
    a ^ w.length ≤ |derivWithin (wordMap f w) I x| := by
  induction w with
  | nil => simp [derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
  | cons i w ih =>
    rw [word_derivative hf i w hx, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hlow i _ (word_mapsTo hf w hx)) ih (pow_nonneg ha _) (abs_nonneg _)

/-! ### Secant bounds and Lipschitz constants of word maps -/

/-- Letters with `|f_i x - f_i y| ≤ c |x - y|` on `I` give
`|f_w x - f_w y| ≤ c ^ |w| |x - y|` on `I`. -/
theorem abs_sub_le_pow_mul (hm : ∀ i, MapsTo (f i) I I) {c : ℝ}
    (hl : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ c * |x - y|) (w : List ι) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : |wordMap f w x - wordMap f w y| ≤ c ^ w.length * |x - y| := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hc : 0 ≤ c := by simpa using (abs_nonneg _).trans (hl i 1 one_I 0 zero_I)
    exact (hl i _ (mapsTo_wordMap hm w hx) _ (mapsTo_wordMap hm w hy)).trans
      ((mul_le_mul_of_nonneg_left ih hc).trans_eq (by simp [pow_succ]; ring))

/-- Letters with `c ≤ |f_i'|` on `I` give `c ^ |w| ≤ ‖f_w'‖`. -/
theorem pow_le_intervalLip_wordMap (hf : ∀ i, C1Branch (f i)) {c : ℝ} (hc : 0 ≤ c)
    {w : List ι} (hw : ∀ i ∈ w, ∀ x ∈ I, c ≤ |derivWithin (f i) I x|) :
    c ^ w.length ≤ intervalLip (wordMap f w) := by
  have hm := mapsTo_wordMap fun i => (hf i).1.1
  have h : c ^ w.length * |1 - 0| ≤ |wordMap f w 1 - wordMap f w 0| := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.length_cons, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih fun j hj => hw j (by simp [hj])) hc).trans
        (le_abs_sub_of_deriv (hf i).1.2.1 (hw i (by simp)) (hm w one_I) (hm w zero_I))
  simpa using h.trans (lip_bound (contDiffOn_wordMap (fun i => (hf i).1) w) one_I zero_I)

/-- The composition bound `‖f_{uw}'‖ ≤ ‖f_u'‖ ‖f_w'‖` for self-maps of `I` with bounded
secant slopes. -/
theorem intervalLip_append_le_of (hm : ∀ i, MapsTo (f i) I I) {c : ℝ}
    (hl : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |f i x - f i y| ≤ c * |x - y|) (u w : List ι) :
    intervalLip (wordMap f (u ++ w)) ≤
      intervalLip (wordMap f u) * intervalLip (wordMap f w) := by
  refine intervalLip_le fun x hx y hy => ?_
  have hM := mapsTo_wordMap hm w
  rw [wordMap_append, Function.comp_apply, Function.comp_apply, mul_assoc]
  exact (lip_bound_of_le (fun _ hx _ hy => abs_sub_le_pow_mul hm hl u hx hy) (hM hx)
    (hM hy)).trans (mul_le_mul_of_nonneg_left (lip_bound_of_le
      (fun _ hx _ hy => abs_sub_le_pow_mul hm hl w hx hy) hx hy) (intervalLip_nonneg _))

/-- The composition bound `‖f_{uw}'‖ ≤ ‖f_u'‖ ‖f_w'‖` for `C¹` branches. -/
theorem intervalLip_append_le (hf : ∀ i, C1Branch (f i)) (u w : List ι) :
    intervalLip (wordMap f (u ++ w)) ≤
      intervalLip (wordMap f u) * intervalLip (wordMap f w) :=
  intervalLip_append_le_of (fun i => (hf i).1.1) (fun i _ hx _ hy => (lip_bound (hf i).1.2.1 hx
    hy).trans (mul_le_mul_of_nonneg_right (hf i).1.2.2.le (abs_nonneg _))) u w

/-- Letters with `‖f_i'‖ ≤ c_i` give `‖f_w'‖ ≤ ∏ c_{w_k}`. -/
theorem intervalLip_le_prod (hf : ∀ i, C1Branch (f i)) {c : ι → ℝ}
    (hc : ∀ i, intervalLip (f i) ≤ c i) (w : List ι) :
    intervalLip (wordMap f w) ≤ (w.map c).prod := by
  induction w with
  | nil => exact intervalLip_le fun x _ y _ => by simp
  | cons i w ih =>
    exact (intervalLip_append_le hf [i] w).trans
      (mul_le_mul (hc i) ih (intervalLip_nonneg _) ((intervalLip_nonneg _).trans (hc i)))

/-- Word maps of `C¹` branches satisfy `‖f_w'‖ ≤ 1`. -/
theorem intervalLip_le_one (hf : ∀ i, C1Branch (f i)) (w : List ι) :
    intervalLip (wordMap f w) ≤ 1 := by
  simpa using intervalLip_le_prod hf (c := fun _ => 1) (fun i => (hf i).1.2.2.le) w

/-- Letters with `‖f_i'‖ ≤ b` give `|f_w x - f_w y| ≤ b ^ |w| |x - y|` on `I`. -/
theorem word_distance (hf : ∀ i, RegularBranch α (f i)) {b : ℝ}
    (hfLip : ∀ i, intervalLip (f i) ≤ b) (w : List ι) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap f w x - wordMap f w y| ≤ b ^ w.length * |x-y| :=
  abs_sub_le_pow_mul (fun i => (hf i).1) (fun i _ hx _ hy => (lip_bound (hf i).2.1 hx hy).trans
    (mul_le_mul_of_nonneg_right (hfLip i) (abs_nonneg _))) w hx hy

/-! ### Uniform bounds -/

/-- Uniform bounds for the letters: `a ≤ |f_i'|` on `I` and `‖f_i'‖ ≤ b < 1`. -/
theorem generator_bounds [Finite ι] [Nonempty ι] (hf : ∀ i, C1Branch (f i)) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ b < 1 ∧ (∀ i, intervalLip (f i) ≤ b) ∧
      ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x| := by
  choose a ha h using fun i => (hf i).2
  obtain ⟨i, hi⟩ := Finite.exists_min a
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => intervalLip (f i)
  exact ⟨a i, intervalLip (f j), ha i, intervalLip_nonneg _, (hf j).1.2.2, hj,
    fun k x hx => (hi k).trans (h k x hx)⟩

/-- Uniform constants `0 < a ≤ b < 1` with `a ^ |w| ≤ ‖f_w'‖ ≤ b ^ |w|` for every word. -/
theorem exists_word_bounds [Finite ι] [Nonempty ι] (hf : ∀ i, C1Branch (f i)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ w : List ι,
      a ^ w.length ≤ intervalLip (wordMap f w) ∧ intervalLip (wordMap f w) ≤ b ^ w.length := by
  obtain ⟨a, b, ha, -, hb1, hLip, hlow⟩ := generator_bounds hf
  have hw (w : List ι) : a ^ w.length ≤ intervalLip (wordMap f w) :=
    pow_le_intervalLip_wordMap hf ha.le fun k _ => hlow k
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨a, b, ha, (show a ≤ intervalLip (f j) by simpa using hw [j]).trans (hLip j), hb1,
    fun w => ⟨hw w, by simpa using intervalLip_le_prod hf hLip w⟩⟩

/-- The Lipschitz constant of a word map of `C¹` branches is positive. -/
theorem intervalLip_pos [Finite ι] [Nonempty ι] (hf : ∀ i, C1Branch (f i)) (w : List ι) :
    0 < intervalLip (wordMap f w) := by
  obtain ⟨a, _, ha, _, _, hw⟩ := exists_word_bounds hf
  exact (pow_pos ha _).trans_le (hw w).1

/-! ### Bounded distortion -/

/-- Bounded distortion with a Hölder modulus: `|f_w'(x)| ≤ exp (C |x - y| ^ α) |f_w'(y)|`.
Adding an innermost letter contracts the Hölder error by a factor of `b ^ α`. -/
theorem word_distortion_modulus [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤
        Real.exp (C * |x-y| ^ α) * |derivWithin (wordMap f w) I y| := by
  obtain ⟨a, b, ha, hb, hb1, hLip, hlow⟩ := generator_bounds fun i => (hf i).c1Branch
  choose H hH using fun i => (hf i).2.2.2.2
  obtain ⟨M, hM⟩ := Finite.exists_le H
  have hM0 : 0 ≤ M := (hH (Classical.arbitrary ι)).1.trans (hM _)
  obtain ⟨A, hAdef⟩ : ∃ A, A = M / a := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ div_nonneg hM0 ha.le
  have hratio (i : ι) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      |derivWithin (f i) I x| ≤ Real.exp (A * |x-y| ^ α) * |derivWithin (f i) I y| := by
    have hd : 0 ≤ |x-y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    have hdiff : |derivWithin (f i) I x| - |derivWithin (f i) I y| ≤ M * |x-y| ^ α :=
      (abs_sub_abs_le_abs_sub _ _).trans
        (((hH i).2 x hx y hy).trans (mul_le_mul_of_nonneg_right (hM i) hd))
    have hmul := mul_le_mul_of_nonneg_left (hlow i y hy) (mul_nonneg hA hd)
    rw [show A * |x-y| ^ α * a = M * |x-y| ^ α by rw [hAdef]; field_simp] at hmul
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (A * |x-y| ^ α))
      (abs_nonneg (derivWithin (f i) I y))]
  let C := A / (1 - b ^ α)
  have hden : 0 < 1 - b ^ α := sub_pos.mpr (Real.rpow_lt_one hb hb1 hα)
  have hC : 0 ≤ C := div_nonneg hA hden.le
  have hsum : C * (b ^ α) + A = C := by
    linear_combination -(div_mul_cancel₀ A hden.ne')
  have h (w : List ι) : ∀ x ∈ I, ∀ y ∈ I, |derivWithin (wordMap f w) I x| ≤
      Real.exp (C * |x-y| ^ α) * |derivWithin (wordMap f w) I y| := by
    induction w using List.reverseRecOn with
    | nil =>
      intro x hx y hy
      rw [wordMap_nil, derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx),
        derivWithin_id y I ((uniqueDiffOn_Icc zero_lt_one) y hy), abs_one, mul_one]
      exact Real.one_le_exp (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    | append_singleton w i ih =>
      intro x hx y hy
      have hchain (p : ℝ) (hp : p ∈ I) : derivWithin (wordMap f (w ++ [i])) I p =
          derivWithin (wordMap f w) I (f i p) * derivWithin (f i) I p := by
        simpa using word_derivative_append hf w [i] hp
      have hd : |f i x - f i y| ≤ b * |x-y| :=
        (lip_bound (hf i).2.1 hx hy).trans (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))
      have he : C * |f i x - f i y| ^ α + A * |x-y| ^ α ≤ C * |x-y| ^ α := by
        have hpow := Real.rpow_le_rpow (abs_nonneg _) hd hα.le
        rw [Real.mul_rpow hb (abs_nonneg _)] at hpow
        calc _ ≤ C * (b ^ α * |x-y| ^ α) + A * |x-y| ^ α := by gcongr
             _ = _ := by rw [← mul_assoc, ← add_mul, hsum]
      rw [hchain _ hx, hchain _ hy, abs_mul, abs_mul]
      calc _ ≤ (Real.exp (C * |f i x - f i y| ^ α) * |derivWithin (wordMap f w) I (f i y)|) *
            (Real.exp (A * |x-y| ^ α) * |derivWithin (f i) I y|) :=
              mul_le_mul (ih _ ((hf i).1 hx) _ ((hf i).1 hy)) (hratio i x hx y hy)
                (abs_nonneg _) (by positivity)
        _ = Real.exp (C * |f i x - f i y| ^ α + A * |x-y| ^ α) *
              (|derivWithin (wordMap f w) I (f i y)| * |derivWithin (f i) I y|) := by
              rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  exact ⟨C, hC, h⟩

/-- Hölder continuity of word derivatives with a seminorm proportional to the size of the
word map. -/
theorem word_derivWithin_holder [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x - derivWithin (wordMap f w) I y| ≤
        intervalLip (wordMap f w) * (C * |x - y| ^ α) := by
  obtain ⟨C, hC, hratio⟩ := word_distortion_modulus hα hf
  refine ⟨C, hC, fun w x hx y hy => ?_⟩
  have hdir {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) :
      |derivWithin (wordMap f w) I p| - |derivWithin (wordMap f w) I q| ≤
        intervalLip (wordMap f w) * (C * |p - q| ^ α) := by
    have hv : 0 ≤ C * |p - q| ^ α := mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    have h₁ := mul_le_mul_of_nonneg_left (hratio w p hp q hq) (Real.exp_pos (-(C * |p - q| ^ α))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h₁
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C * |p - q| ^ α)))
      (abs_nonneg (derivWithin (wordMap f w) I p)),
      mul_le_mul_of_nonneg_right (derivative_le_lip (word_contDiffOn hf w) hp) hv]
  rw [abs_sub_eq_of_ne_zero ((word_contDiffOn hf w).continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl) (fun z hz => word_derivative_ne_zero hf w hz) hx hy]
  have h₁ := hdir hx hy
  have h₂ := hdir hy hx
  rw [abs_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

theorem bounded_distortion [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y| := by
  obtain ⟨C,hC,h⟩ := word_distortion_modulus hα hf
  refine ⟨Real.exp C, Real.one_le_exp hC, fun w x hx y hy => (h w x hx y hy).trans ?_⟩
  gcongr
  exact mul_le_of_le_one_right hC
    (Real.rpow_le_one (abs_nonneg _) (Real.dist_le_of_mem_Icc_01 hx hy) hα.le)

/-- Bounded distortion bounds the secants of word maps from below by their Lipschitz
constants. -/
theorem lip_mul_le (hf : ∀ i, RegularBranch α (f i)) {D : ℝ}
    (hD : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y|)
    (w : List ι) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y| := by
  obtain ⟨z, hz, he⟩ := secant (word_contDiffOn hf w) hx hy
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (intervalLip_le_of_deriv (word_contDiffOn hf w) fun p hp =>
    hD w p hp z hz) (abs_nonneg _)

/-! ### Small cylinders and covers of the attractor -/

/-- Every point of the attractor lies in a cylinder `f_c(K)` whose Lipschitz constant lies in
`[ϱ a / D, ϱ]`. -/
theorem exists_cylinder_scale [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {K : Set ℝ} (hK : IsAttractor f K) {a D : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hD : 1 ≤ D)
    (hlow : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    {y ϱ : ℝ} (hy : y ∈ K) (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    ∃ c : List ι, y ∈ wordMap f c '' K ∧ ϱ * a ≤ D * intervalLip (wordMap f c) ∧
      intervalLip (wordMap f c) ≤ ϱ := by
  obtain ⟨_, b, -, -, hb1, hw⟩ := exists_word_bounds fun i => (hf i).c1Branch
  -- Adding a letter shrinks the Lipschitz constant by at most `a / D`.
  have hchild (c : List ι) (i : ι) :
      intervalLip (wordMap f c) * a ≤ D * intervalLip (wordMap f (c ++ [i])) := by
    have h1 := derivative_le_lip (word_contDiffOn hf (c ++ [i])) zero_I
    rw [word_derivative_append hf c [i] zero_I, abs_mul] at h1
    calc intervalLip (wordMap f c) * a
        ≤ D * |derivWithin (wordMap f c) I (f i 0)| * |derivWithin (wordMap f [i]) I 0| :=
          mul_le_mul (intervalLip_le_of_deriv (word_contDiffOn hf c) fun z hz =>
            hdist c z hz _ ((hf i).1 zero_I)) (hlow i 0 zero_I) ha.le (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hlow0 : ϱ * a ≤ D * intervalLip (wordMap f ([] : List ι)) := by
    have h1 : 1 ≤ intervalLip (wordMap f ([] : List ι)) := by simpa using (hw []).1
    nlinarith
  have hy0 : y ∈ wordMap f [] '' K := ⟨y, hy, rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hϱ hb1
  replace hn : b ^ (([] : List ι).length + n) ≤ ϱ := by simpa using hn.le
  generalize ([] : List ι) = c at hlow0 hy0 hn
  induction n generalizing c with
  | zero => exact ⟨c, hy0, hlow0, (hw c).2.trans hn⟩
  | succ n ih =>
    obtain ⟨y', hy', rfl⟩ := hy0
    by_cases hc : intervalLip (wordMap f c) ≤ ϱ
    · exact ⟨c, ⟨y', hy', rfl⟩, hlow0, hc⟩
    rw [hK.eq_iUnion] at hy'
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy'
    exact ih (c ++ [i]) ((mul_le_mul_of_nonneg_right (not_le.mp hc).le ha.le).trans (hchild c i))
      ⟨z, hz, by rw [wordMap_append]; rfl⟩ (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hn)

/-- A cylinder inside a ball about a point of the attractor has expansion
comparable to the ball radius on the entire interval. -/
theorem small_cylinders [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    {K : Set ℝ} (hK : IsAttractor f K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      ∃ w : List ι, MapsTo (wordMap f w) I (Metric.closedBall x r) ∧
        ∀ y ∈ I, ∀ z ∈ I, c*r*|y-z| ≤ |wordMap f w y - wordMap f w z| := by
  obtain ⟨a, -, ha, -, -, -, hlow⟩ := generator_bounds fun i => (hf i).c1Branch
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  have ha' : 0 < min a 1 := lt_min ha one_pos
  refine ⟨min a 1 / D ^ 2, by positivity, fun x hx r hr hr1 => ?_⟩
  obtain ⟨w, ⟨y, hy, rfl⟩, hlo, hup⟩ := exists_cylinder_scale hf hK ha' (min_le_right _ _) hD
    (fun i x hx => (min_le_left _ _).trans (hlow i x hx)) hdist hx hr hr1.le
  refine ⟨w, fun z hz => ?_, fun p hp q hq => ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq]
    exact (lip_bound (word_contDiffOn hf w) hz (hK.subset_I hy)).trans ((mul_le_mul hup
      (Real.dist_le_of_mem_Icc_01 hz (hK.subset_I hy)) (abs_nonneg _) hr.le).trans_eq (mul_one r))
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (lip_mul_le hf hdist w hp hq) (zero_le_one.trans hD),
      abs_nonneg (p - q)]

/-- Falconer's implicit theorem for the attractor: for `t ≥ 0` with `dim_H K ≤ t` there is `C`
such that for every `0 < r ≤ 1` the attractor lies within distance `r` of `N` points with
`N r ^ t ≤ C`. -/
theorem exists_cover [Fintype ι] [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    {K : Set ℝ} (hK : IsAttractor f K) {t : ℝ} (ht : 0 ≤ t) (hdim : dimH K ≤ ENNReal.ofReal t) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ Z : Finset ℝ,
      (Z.card : ℝ) * r ^ t ≤ C ∧ ∀ x ∈ K, ∃ z ∈ Z, |x - z| ≤ r := by
  obtain ⟨c, hc, hcyl⟩ := small_cylinders hα hf hK
  refine ⟨((3 + c) / c) ^ t, fun r hr hr1 => ?_⟩
  set ρ := r / (3 + c) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have hcρ : c * ρ < 1 := by rw [hρ, mul_div_assoc', div_lt_one (by positivity)]; nlinarith
  have hpos : 0 < (c * ρ) ^ t := by positivity
  obtain ⟨Z, hZ, hcov⟩ := Covers.exists_cover (A := K) (n := ⌊1 / (c * ρ) ^ t⌋₊) hr.le
    fun F hF hFsep => by
      refine Nat.le_floor ((le_div_iff₀ hpos).mpr ?_)
      have hcont : ContinuousAt (fun s : ℝ => (F.card : ℝ) * (c * ρ) ^ s) t :=
        continuousAt_const.mul (Real.continuousAt_const_rpow (by positivity))
      refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      have hs0 : 0 < s := ht.trans_lt hs
      -- The word maps of `small_cylinders` near the points of `F` are expanding self-maps of
      -- `K` with `ρ`-separated images.
      refine le_of_not_gt fun hge => ?_
      choose w hw hbi using fun x : F => hcyl x (hF x.2) ρ hρ0 hρ1
      obtain ⟨x₀, hx₀⟩ : F.Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hge; linarith
      have hμ := Implicit.hausdorffMeasure_ne_zero (ι := F) hK.isCompact ⟨x₀, hF hx₀⟩
        (g := fun x => wordMap f (w x)) (η := ρ) (t := s.toNNReal) (by positivity) hcρ hρ0
        (Real.toNNReal_pos.2 hs0) (by simpa [Real.coe_toNNReal _ hs0.le] using hge.le)
        (fun x _ hy => hK.wordMap_mem _ hy) (fun x y hy z hz => hbi x y (hK.subset_I hy) z
          (hK.subset_I hz)) fun x x' hxx' y hy z hz => by
          have ha := hw x (hK.subset_I hy)
          have hb := hw x' (hK.subset_I hz)
          rw [Metric.mem_closedBall, Real.dist_eq] at ha hb
          have h3 : 3 * ρ ≤ r := by rw [hρ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith [hFsep x x.2 x' x'.2 fun h => hxx' (Subtype.ext h), abs_sub_comm (x : ℝ)
            (wordMap f (w x) y), abs_sub_le (x : ℝ) (wordMap f (w x) y) x',
            abs_sub_le (wordMap f (w x) y) (wordMap f (w x') z) x']
      exact hμ (hausdorffMeasure_of_dimH_lt
        (hdim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr hs)))
  refine ⟨Z, ?_, hcov⟩
  calc (Z.card : ℝ) * r ^ t = Z.card * (c * ρ) ^ t * ((3 + c) / c) ^ t := by
        rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), hρ]
        field_simp
    _ ≤ ((3 + c) / c) ^ t := mul_le_of_le_one_left (by positivity) ((le_div_iff₀ hpos).mp
        ((Nat.cast_le.mpr hZ).trans (Nat.floor_le (by positivity))))

/-! ### Attractors of regular branches -/

/-- A finite system of regular branches has an attractor: the closure of the orbit of a fixed
point of one branch. -/
theorem exists_attractor [Finite ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i)) :
    ∃ K, IsAttractor f K := by
  let i : ι := Classical.choice inferInstance
  obtain ⟨p,hp,he⟩ :=
    exists_mem_Icc_isFixedPt_of_mapsTo (hf i).2.1.continuousOn zero_le_one (hf i).1
  let V := Set.range fun w : List ι => wordMap f w p
  have hsub : V ⊆ I := fun _ ⟨w,hw⟩ => hw ▸ word_mapsTo hf w hp
  have hV : V = ⋃ j, f j '' V := by
    apply Subset.antisymm
    · rintro _ ⟨(_|⟨j,w⟩),rfl⟩
      · exact mem_iUnion.mpr ⟨i,p,⟨[],rfl⟩,he⟩
      · exact mem_iUnion.mpr ⟨j,_,⟨w,rfl⟩,rfl⟩
    · apply iUnion_subset
      rintro j _ ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨j::w,rfl⟩
  have hcl := closure_minimal hsub isClosed_Icc
  have hcomp := isCompact_Icc.of_isClosed_subset isClosed_closure hcl
  have hc (j : ι) := (hf j).2.1.continuousOn.mono hcl
  refine ⟨closure V,⟨p,subset_closure ⟨[],rfl⟩⟩,hcomp,hcl,Subset.antisymm ?_ ?_⟩
  · calc closure V = closure (⋃ j, f j '' V) := congrArg closure hV
         _ = ⋃ j, closure (f j '' V) := closure_iUnion_of_finite _
         _ ⊆ ⋃ j, f j '' closure V := iUnion_mono fun j =>
           closure_minimal (image_mono subset_closure)
             (hcomp.image_of_continuousOn (hc j)).isClosed
  · refine iUnion_subset fun j => (hc j).image_closure.trans (closure_mono ?_)
    exact (subset_iUnion (fun i => f i '' V) j).trans hV.symm.subset

/-- Every closed invariant set contains the attractor, also for a subsystem of a
larger labelled system. -/
theorem subset_of_invariant [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {K S : Set ℝ} (hK : IsAttractor f K) (hc : IsClosed S) (hS : S.Nonempty)
    (hSI : S ⊆ I) (hm : ∀ i, MapsTo (f i) S S) : K ⊆ S := by
  obtain ⟨_,b,_,hb,hb1,hLip,_⟩ := generator_bounds fun i => (hf i).c1Branch
  obtain ⟨z,hz⟩ := hS
  intro x hx
  choose w hw y hy he using fun n => hK.exists_word n hx
  apply hc.mem_of_tendsto (b := atTop) (f := fun n => wordMap f (w n) z) _
    (Eventually.of_forall fun n => mapsTo_wordMap hm _ hz)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => show dist (wordMap f (w n) z) x ≤ b ^ n from ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb1)
  rw [← he n, Real.dist_eq]
  have H := word_distance hf hLip (w n) (hSI hz) (hK.subset_I (hy n))
  rw [hw n] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (Real.dist_le_of_mem_Icc_01 (hSI hz)
    (hK.subset_I (hy n))) (pow_nonneg hb n)).trans_eq (mul_one _))

/-! ### Small positive reals -/

/-- Small positive reals lie below a given positive bound. -/
theorem eventually_lt {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < d :=
  (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds

/-- Small positive reals lie below the distance of two disjoint compact sets of the line. -/
theorem eventually_lt_abs_sub {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ B, r < |a - b| := by
  obtain ⟨d, hd, h⟩ := Metric.exists_pos_forall_lt_edist hA hB.isClosed hAB
  filter_upwards [eventually_lt (NNReal.coe_pos.2 hd)] with r hr a ha b hb
  have := h a ha b hb
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at this
  exact hr.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg d.2).1 this)

end SmoothDimensionDrop.IntervalGeometry
