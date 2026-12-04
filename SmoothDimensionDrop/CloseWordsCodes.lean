module

public import SmoothDimensionDrop.IntervalGeometry
public import SmoothDimensionDrop.PositiveMeasureDefs

@[expose] public section

/-! Codes of word maps. A word map is recorded, up to errors of order `s`, by its value at a
base point and its derivative at the grid points `k / Q`. Two word maps of size comparable to
`r` with equal codes at a scale `s` proportional to `r` are `C¹`-close relative to their
size. -/

namespace SmoothDimensionDrop.CloseWords

open Filter Topology IntervalGeometry

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- The grid points `k / Q`, `k ≤ Q`, lie in `I`. -/
theorem grid_mem_I {Q : ℕ} (k : Fin (Q + 1)) : ((k : ℕ) : ℝ) / Q ∈ I :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (Nat.cast_nonneg _)⟩

/-- Every point of `I` lies within `1 / Q` of a grid point `k / Q`. -/
theorem exists_grid_point {Q : ℕ} (hQ : 0 < Q) {x : ℝ} (hx : x ∈ I) :
    ∃ k : Fin (Q + 1), |x - ((k : ℕ) : ℝ) / Q| ≤ 1 / Q := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hxQ : 0 ≤ x * Q := mul_nonneg hx.1 hQ'.le
  refine ⟨⟨⌊x * Q⌋₊, (Nat.floor_lt hxQ).mpr (by push_cast; nlinarith [hx.2])⟩, ?_⟩
  have h1 := Nat.floor_le hxQ
  have h2 := Nat.lt_floor_add_one (x * Q)
  rw [show x - ((⌊x * Q⌋₊ : ℕ) : ℝ) / Q = (x * Q - ⌊x * Q⌋₊) / Q by field_simp, abs_div,
    abs_of_pos hQ', div_le_div_iff_of_pos_right hQ', abs_le]
  constructor <;> linarith

/-- The code of a map `g` at scale `s` relative to the base point `p` and the centre `z`:
the cell of `g p - z` and the cells of the derivative at the grid points `k / Q`, in units
of `s`. -/
noncomputable def code (g : ℝ → ℝ) (Q : ℕ) (s p z : ℝ) : ℤ × (Fin (Q + 1) → ℤ) :=
  (⌊(g p - z) / s⌋, fun k => ⌊derivWithin g I (((k : ℕ) : ℝ) / Q) / s⌋)

/-- The codes with all coordinates in `[-M, M]`. -/
def codeBox (Q M : ℕ) : Finset (ℤ × (Fin (Q + 1) → ℤ)) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

/-- A map with `|g p - z| ≤ M s` and derivative bounded by `M s` on `I` has its code at
scale `s` in the box of size `M`. -/
theorem code_mem_codeBox {g : ℝ → ℝ} {Q M : ℕ} {s p z : ℝ} (hs : 0 < s)
    (h0 : |g p - z| ≤ M * s) (hd : ∀ x ∈ I, |derivWithin g I x| ≤ M * s) :
    code g Q s p z ∈ codeBox Q M := by
  have key : ∀ y : ℝ, |y| ≤ M * s → ⌊y / s⌋ ∈ Finset.Icc (-(M : ℤ)) M := fun y hy => by
    have h : |y / s| ≤ M := by rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    obtain ⟨h1, h2⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith),
      Int.floor_le_iff.mpr (by push_cast; linarith)⟩
  exact Finset.mem_product.mpr
    ⟨key _ h0, Fintype.mem_piFinset.mpr fun k => key _ (hd _ (grid_mem_I k))⟩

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

/-- Word maps of size at most `r` with equal codes at the scale `s = η a r / 4` are
`η`-close when `a r < ‖f_u‖` and the grid satisfies `C (1 / Q) ^ α ≤ η a / 4`: equal codes
give derivatives within `3 s` by the Hölder bound, and then values within `4 s`. -/
theorem close_of_code_eq (hf : ∀ i, RegularBranch α (f i)) (hα : 0 < α) {C : ℝ}
    (hC : 0 ≤ C)
    (hH : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x - derivWithin (wordMap f w) I y| ≤
        intervalLip (wordMap f w) * (C * |x - y| ^ α))
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) {Q : ℕ} (hQ : 0 < Q)
    (hCQ : C * (1 / Q : ℝ) ^ α ≤ η * a / 4) {r p z : ℝ} (hr : 0 < r) (hp : p ∈ I)
    {u w : List ι} (hu : a * r < intervalLip (wordMap f u))
    (hu' : intervalLip (wordMap f u) ≤ r) (hw' : intervalLip (wordMap f w) ≤ r)
    (he : code (wordMap f u) Q (η * a / 4 * r) p z =
      code (wordMap f w) Q (η * a / 4 * r) p z) :
    PositiveMeasure.Close f η u w := by
  set s := η * a / 4 * r with hs_def
  have hs : 0 < s := by positivity
  have hfl {v v' : ℝ} (h : ⌊v / s⌋ = ⌊v' / s⌋) : |v - v'| < s := by
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  have hd : ∀ x ∈ I,
      |derivWithin (wordMap f u) I x - derivWithin (wordMap f w) I x| ≤ 3 * s := by
    intro x hx
    obtain ⟨k, hxk⟩ := exists_grid_point hQ hx
    have hH' (v : List ι) (hv : intervalLip (wordMap f v) ≤ r) :
        |derivWithin (wordMap f v) I x - derivWithin (wordMap f v) I (((k : ℕ) : ℝ) / Q)| ≤ s :=
      (hH v x hx _ (grid_mem_I k)).trans (by
        calc intervalLip (wordMap f v) * (C * |x - ((k : ℕ) : ℝ) / Q| ^ α)
            ≤ r * (C * (1 / Q : ℝ) ^ α) := by gcongr
          _ ≤ s := by rw [hs_def, mul_comm]; exact mul_le_mul_of_nonneg_right hCQ hr.le)
    obtain ⟨h1, h1'⟩ := abs_le.mp (hH' u hu')
    obtain ⟨h2, h2'⟩ := abs_le.mp (hH' w hw')
    obtain ⟨h3, h3'⟩ := abs_lt.mp (hfl (congrFun (congrArg Prod.snd he) k))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : ∀ x ∈ I, |wordMap f u x - wordMap f w x| ≤ 4 * s := by
    intro x hx
    have hu1 := word_contDiffOn hf u
    have hw1 := word_contDiffOn hf w
    obtain ⟨q, hq, he'⟩ := secant (hu1.sub hw1) hx hp
    rw [derivWithin_fun_sub (hu1.differentiableOn one_ne_zero q hq)
      (hw1.differentiableOn one_ne_zero q hq)] at he'
    have e3 := hfl (congrArg Prod.fst he)
    rw [sub_sub_sub_cancel_right] at e3
    have h := mul_le_mul (hd q hq) (show |x - p| ≤ 1 from Real.dist_le_of_mem_Icc_01 hx hp)
      (abs_nonneg _) (by positivity)
    linarith [abs_sub_abs_le_abs_sub (wordMap f u x - wordMap f w x)
      (wordMap f u p - wordMap f w p)]
  have hηu : η * (a * r) ≤ η * intervalLip (wordMap f u) := mul_le_mul_of_nonneg_left hu.le hη.le
  exact fun x hx => ⟨by linarith [hv x hx], by linarith [hd x hx]⟩

end SmoothDimensionDrop.CloseWords
