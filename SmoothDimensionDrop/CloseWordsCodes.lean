module

public import SmoothDimensionDrop.PositiveMeasureDefs
public import SmoothDimensionDrop.CoordinateTransport

@[expose] public section

/-! Codes of word maps. A word map at scale `r` is recorded, up to errors of order `r ε`,
by the value at `0` and the derivative at the grid points `k / Q`. Two word maps of size
comparable to `r` with equal codes are `C¹`-close relative to their size. -/

namespace SmoothDimensionDrop.CloseWords

open Set Filter Topology

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- The derivative of a word map does not vanish on `I`. -/
theorem word_derivWithin_ne_zero (hf : ∀ i, RegularBranch α (f i)) (w : List ι) {x : ℝ}
    (hx : x ∈ I) : derivWithin (wordMap f w) I x ≠ 0 := by
  induction w with
  | nil =>
    rw [wordMap_nil, derivWithin_id x I ((uniqueDiffOn_Icc zero_lt_one) x hx)]
    exact one_ne_zero
  | cons i w ih =>
    rw [IntervalGeometry.word_derivative hf i w hx]
    exact mul_ne_zero ((hf i).2.2.1 _ (IntervalGeometry.word_mapsTo hf w hx)) ih

/-- A continuous function without zeros on `I` has constant sign there, so the distance of
two of its values equals the distance of their absolute values. -/
theorem abs_sub_eq_of_ne_zero {u : ℝ → ℝ} (hu : ContinuousOn u I)
    (hn : ∀ x ∈ I, u x ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |u x - u y| = |(|u x| - |u y|)| := by
  have exclude {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hn' : u a < 0) (hp : 0 < u b) : False := by
    obtain ⟨z, hz, hzero⟩ := isPreconnected_Icc.intermediate_value ha hb hu
      (show 0 ∈ Icc (u a) (u b) from ⟨hn'.le, hp.le⟩)
    exact hn z hz hzero
  rcases lt_or_gt_of_ne (hn x hx) with hx' | hx' <;>
    rcases lt_or_gt_of_ne (hn y hy) with hy' | hy'
  · rw [abs_of_neg hx', abs_of_neg hy', neg_sub_neg, abs_sub_comm]
  · exact (exclude hx hy hx' hy').elim
  · exact (exclude hy hx hy' hx').elim
  · rw [abs_of_pos hx', abs_of_pos hy']

/-- Hölder continuity of word derivatives with a seminorm proportional to the size of the
word map. -/
theorem word_derivWithin_holder [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x - derivWithin (wordMap f w) I y| ≤
        C * intervalLip (wordMap f w) * |x - y| ^ α := by
  obtain ⟨C, hC, hratio⟩ := IntervalGeometry.word_distortion_modulus hα hf
  refine ⟨C, hC, fun w x hx y hy => ?_⟩
  have hdir {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) :
      |derivWithin (wordMap f w) I p| - |derivWithin (wordMap f w) I q| ≤
        C * intervalLip (wordMap f w) * |p - q| ^ α := by
    have h := CoordinateTransport.sub_le_of_exp_ratio (abs_nonneg _)
      (ConformalPressure.derivative_le_lip (IntervalGeometry.word_contDiffOn hf w) hp)
      (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)) (hratio w p hp q hq)
    linarith [show intervalLip (wordMap f w) * (C * |p - q| ^ α) =
      C * intervalLip (wordMap f w) * |p - q| ^ α by ring]
  rw [abs_sub_eq_of_ne_zero ((IntervalGeometry.word_contDiffOn hf w).continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl) (fun _ hz => word_derivWithin_ne_zero hf w hz) hx hy]
  have h₁ := hdir hx hy
  have h₂ := hdir hy hx
  rw [abs_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- The grid points `k / Q`, `k ≤ Q`, lie in `I`. -/
theorem grid_mem_I {Q : ℕ} (k : Fin (Q + 1)) : ((k : ℕ) : ℝ) / Q ∈ I :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (Nat.cast_nonneg _)⟩

/-- Every point of `I` lies within `1 / Q` of a grid point `k / Q`. -/
theorem exists_grid_point {Q : ℕ} (hQ : 0 < Q) {x : ℝ} (hx : x ∈ I) :
    ∃ k : Fin (Q + 1), |x - ((k : ℕ) : ℝ) / Q| ≤ 1 / Q := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hxQ : 0 ≤ x * Q := mul_nonneg hx.1 hQ'.le
  have hxQ1 : x * Q ≤ Q := by nlinarith [hx.2]
  refine ⟨⟨⌊x * Q⌋₊, (Nat.floor_lt hxQ).mpr (by push_cast; linarith)⟩, ?_⟩
  have h1 := Nat.floor_le hxQ
  have h2 := Nat.lt_floor_add_one (x * Q)
  have he : x - ((⌊x * Q⌋₊ : ℕ) : ℝ) / Q = (x * Q - ⌊x * Q⌋₊) / Q := by field_simp
  simp only
  rw [he, abs_div, abs_of_pos hQ', div_le_div_iff_of_pos_right hQ', abs_le]
  constructor <;> linarith

/-- Equal floors in units of `s > 0` give distance less than `s`. -/
theorem abs_sub_lt_of_floor_div_eq {u v s : ℝ} (hs : 0 < s) (h : ⌊u / s⌋ = ⌊v / s⌋) :
    |u - v| < s := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this

/-- Two `C¹` maps whose derivatives have Hölder seminorm `L` and agree on the grid up to
`r ε` have derivatives within `3 r ε` on `I`. -/
theorem derivWithin_close_of_floor_eq {g₁ g₂ : ℝ → ℝ} {L r ε : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hα : 0 < α) (hr : 0 < r) (hε : 0 < ε) (hL0 : 0 ≤ L) (hL : L * (1 / Q : ℝ) ^ α ≤ ε * r)
    (hh₁ : ∀ x ∈ I, ∀ y ∈ I, |derivWithin g₁ I x - derivWithin g₁ I y| ≤ L * |x - y| ^ α)
    (hh₂ : ∀ x ∈ I, ∀ y ∈ I, |derivWithin g₂ I x - derivWithin g₂ I y| ≤ L * |x - y| ^ α)
    (hk : ∀ k : Fin (Q + 1), ⌊derivWithin g₁ I (((k : ℕ) : ℝ) / Q) / (r * ε)⌋ =
      ⌊derivWithin g₂ I (((k : ℕ) : ℝ) / Q) / (r * ε)⌋) {x : ℝ} (hx : x ∈ I) :
    |derivWithin g₁ I x - derivWithin g₂ I x| ≤ 3 * (ε * r) := by
  obtain ⟨k, hxk⟩ := exists_grid_point hQ hx
  set p : ℝ := ((k : ℕ) : ℝ) / Q
  have hp : p ∈ I := grid_mem_I k
  have hd : L * |x - p| ^ α ≤ ε * r :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxk hα.le) hL0).trans hL
  have e1 := hh₁ x hx p hp
  have e2 := hh₂ x hx p hp
  have e3 := abs_sub_lt_of_floor_div_eq (by positivity : 0 < r * ε) (hk k)
  have t1 := abs_sub_le (derivWithin g₁ I x) (derivWithin g₁ I p) (derivWithin g₂ I x)
  have t2 := abs_sub_le (derivWithin g₁ I p) (derivWithin g₂ I p) (derivWithin g₂ I x)
  rw [abs_sub_comm (derivWithin g₂ I p)] at t2
  rw [mul_comm r ε] at e3
  linarith

/-- Two `C¹` maps with derivatives within `3 r ε` on `I` and values at `0` in the same cell
of size `r ε` are within `4 r ε` on `I`. -/
theorem close_of_floor_eq {g₁ g₂ : ℝ → ℝ} {r ε z : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hg₁ : ContDiffOn ℝ 1 g₁ I) (hg₂ : ContDiffOn ℝ 1 g₂ I)
    (hd : ∀ x ∈ I, |derivWithin g₁ I x - derivWithin g₂ I x| ≤ 3 * (ε * r))
    (h0 : ⌊(g₁ 0 - z) / (r * ε)⌋ = ⌊(g₂ 0 - z) / (r * ε)⌋) {x : ℝ} (hx : x ∈ I) :
    |g₁ x - g₂ x| ≤ 4 * (ε * r) := by
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨p, hp, he⟩ := IntervalGeometry.secant (hg₁.sub hg₂) hx h0I
  have hds : derivWithin (fun y => g₁ y - g₂ y) I p =
      derivWithin g₁ I p - derivWithin g₂ I p :=
    derivWithin_sub (hg₁.differentiableOn one_ne_zero p hp)
      (hg₂.differentiableOn one_ne_zero p hp)
  rw [hds, sub_zero] at he
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hmul : |derivWithin g₁ I p - derivWithin g₂ I p| * |x| ≤ 3 * (ε * r) :=
    (mul_le_mul (hd p hp) hx1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have e3 := abs_sub_lt_of_floor_div_eq (by positivity : 0 < r * ε) h0
  rw [sub_sub_sub_cancel_right, mul_comm r ε] at e3
  have t := abs_sub_le (g₁ x - g₂ x) (g₁ 0 - g₂ 0) 0
  rw [sub_zero, sub_zero] at t
  linarith [abs_sub_comm (g₁ x - g₂ x) (g₁ 0 - g₂ 0)]

/-- The code of a map `g` at scale `r` relative to the centre `z`: the cell of `g 0 - z` and
the cells of the derivative at the grid points `k / Q`, in units of `r ε`. -/
noncomputable def code (g : ℝ → ℝ) (Q : ℕ) (r ε z : ℝ) : ℤ × (Fin (Q + 1) → ℤ) :=
  (⌊(g 0 - z) / (r * ε)⌋, fun k => ⌊derivWithin g I (((k : ℕ) : ℝ) / Q) / (r * ε)⌋)

/-- The codes with all coordinates in `[-M, M]`. -/
def codeBox (Q M : ℕ) : Finset (ℤ × (Fin (Q + 1) → ℤ)) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

theorem floor_mem_Icc {y : ℝ} {M : ℕ} (hy : |y| ≤ M) : ⌊y⌋ ∈ Finset.Icc (-(M : ℤ)) M := by
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [neg_abs_le y]
  · have h : (⌊y⌋ : ℝ) ≤ ((M : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le y, le_abs_self y]
    exact_mod_cast h

/-- A map with `|g 0 - z| ≤ 2 r` and derivative bounded by `r` on `I` has its code at scale
`r` in a box independent of `r` and `z`. -/
theorem code_mem_codeBox {g : ℝ → ℝ} {Q : ℕ} {r ε z : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (h0 : |g 0 - z| ≤ 2 * r) (hd : ∀ x ∈ I, |derivWithin g I x| ≤ r) :
    code g Q r ε z ∈ codeBox Q ⌈2 / ε⌉₊ := by
  have key : ∀ u : ℝ, |u| ≤ 2 * r → |u / (r * ε)| ≤ (⌈2 / ε⌉₊ : ℕ) := by
    intro u hu
    rw [abs_div, abs_of_pos (by positivity : 0 < r * ε), div_le_iff₀ (by positivity)]
    calc |u| ≤ 2 * r := hu
      _ = 2 / ε * (r * ε) := by field_simp
      _ ≤ (⌈2 / ε⌉₊ : ℕ) * (r * ε) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  rw [code, codeBox, Finset.mem_product, Fintype.mem_piFinset]
  exact ⟨floor_mem_Icc (key _ h0),
    fun k => floor_mem_Icc (key _ ((hd _ (grid_mem_I k)).trans (by linarith)))⟩

/-- A grid size `Q` with `C (1 / Q) ^ α ≤ δ`. -/
theorem exists_grid_size {C δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ C * (1 / Q : ℝ) ^ α ≤ δ := by
  have h : Tendsto (fun Q : ℕ => C * (Q : ℝ) ^ (-α)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  obtain ⟨Q, hQ, hlt⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hδ))).exists
  refine ⟨Q, hQ, ?_⟩
  rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
  exact hlt.le

/-- Word maps with equal codes at a scale `r < 2 ‖u‖` are `η`-close, for `ε = η / 8` and a
grid with `C (1 / Q) ^ α ≤ ε`. -/
theorem close_of_code_eq (hf : ∀ i, RegularBranch α (f i)) (hα : 0 < α) {C : ℝ}
    (hC : 0 ≤ C)
    (hH : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x - derivWithin (wordMap f w) I y| ≤
        C * intervalLip (wordMap f w) * |x - y| ^ α)
    {η : ℝ} (hη : 0 < η) {Q : ℕ} (hQ : 0 < Q) (hCQ : C * (1 / Q : ℝ) ^ α ≤ η / 8)
    {r z : ℝ} (hr : 0 < r) {u w : List ι} (hu : r / 2 < intervalLip (wordMap f u))
    (hu' : intervalLip (wordMap f u) ≤ r) (hw' : intervalLip (wordMap f w) ≤ r)
    (he : code (wordMap f u) Q r (η / 8) z = code (wordMap f w) Q r (η / 8) z) :
    PositiveMeasure.Close f η u w := by
  have hε : 0 < η / 8 := by positivity
  have hdist : 0 ≤ ((1 : ℝ) / Q) ^ α := by positivity
  have hL : C * r * (1 / Q : ℝ) ^ α ≤ η / 8 * r := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hCQ hr.le
  have hH' (v : List ι) (hv : intervalLip (wordMap f v) ≤ r) : ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f v) I x - derivWithin (wordMap f v) I y| ≤ C * r * |x - y| ^ α :=
    fun x hx y hy => (hH v x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC)
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hd := fun x (hx : x ∈ I) => derivWithin_close_of_floor_eq hQ hα hr hε
    (mul_nonneg hC hr.le) hL (hH' u hu') (hH' w hw') (fun k => congrFun (congrArg Prod.snd he) k)
    hx
  have hp := fun x (hx : x ∈ I) => close_of_floor_eq hr hε
    (IntervalGeometry.word_contDiffOn hf u) (IntervalGeometry.word_contDiffOn hf w) hd
    (congrArg Prod.fst he) hx
  intro x hx
  constructor
  · nlinarith [hp x hx]
  · nlinarith [hd x hx]

end SmoothDimensionDrop.CloseWords
