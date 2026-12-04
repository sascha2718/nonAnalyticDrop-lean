module

public import SmoothDimensionDrop.RecordedStage

@[expose] public section

namespace SmoothDimensionDrop.RecordedCovers

open Set Filter Topology Metric
open BlockGeometry RecordedStage RecordedPressure

/-- Negative recorded pressure gives a finite open cover of any prescribed total cost. Only
prefixes of addresses in the recorded language are counted. -/
theorem small_open_cover {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
    (P : Model C J r) {b t : ℝ} (h : P.Valid b) (ht : 0 ≤ t) (hr : 0 < r) (hr3 : r ≤ 1/3)
    {p : ℝ} (hp : p < 0) (hlim : Tendsto (fun n : ℕ => Real.log (part P.language
      (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : Fin m → Set ℝ), (∀ i, IsOpen (U i)) ∧ P.attractor ⊆ ⋃ i, U i ∧
      ∑ i, ediam (U i)^t ≤ ENNReal.ofReal ε := by
  classical
  let L := fun w => intervalLip (wordMap P.effective w)
  have hpos (w) : 0 < L w := (pow_pos hr _).trans_le (wordMap_branch_affine hr.le hr3 _ w).1
  let Z := part P.language (fun w => L w ^ t)
  have hZ (n : ℕ) : 0 < Z n := by
    rw [show Z n = _ from part_eq_sum_prefixes ..]
    refine Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hpos _) _) ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,P.address fun _ => .reset,⟨_,rfl⟩,fun _ => rfl⟩⟩
  obtain ⟨n,hcost⟩ := (((tendsto_zero_of_negative_pressure hZ hlim hp).const_mul
    ((4:ℝ)^t)).eventually_lt_const (by simpa using hε)).exists
  let V := prefixes P.language n
  let l (i : V) := L (List.ofFn i.1)
  let B (i : V) := ball (wordMap P.effective (List.ofFn i.1) 0) (2*l i)
  have hdiam (i : V) : ediam (B i) ≤ ENNReal.ofReal (4*l i) :=
    ediam_le_of_forall_dist_le fun x hx y hy => (dist_triangle_right x y _).trans
      (by linarith [(mem_ball.mp hx).le,(mem_ball.mp hy).le])
  let e := (Fintype.equivFin V).symm
  refine ⟨_,B ∘ e,fun _ => isOpen_ball,?_,?_⟩
  · rintro _ ⟨ω,rfl⟩
    let y := P.address ω
    let i : V := ⟨fun k => y k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,⟨ω,rfl⟩,fun _ => rfl⟩⟩
    refine mem_iUnion.mpr ⟨e.symm i,?_⟩
    have hw := project_prefix h.recorded_contracts h.nonneg h.lt_one i.1 y fun _ => rfl
    have htI := project_mem h.recorded_contracts h.nonneg h.lt_one (drop n y)
    have hval : _ ≤ l i * _ := ((wordMap_branch_affine hr.le hr3 P.translation
      (List.ofFn i.1)).2.2 (project P.effective (drop n y)) 0).le
    rw [sub_zero,abs_of_nonneg htI.1] at hval
    simp only [Function.comp_apply,Equiv.apply_symm_apply,B,mem_ball,P.project_address h]
    change dist (project P.effective y) _ < 2*l i
    have hi : 0 < l i := hpos _
    rw [hw,Real.dist_eq]
    exact (hval.trans (mul_le_of_le_one_right hi.le htI.2)).trans_lt (by linarith)
  · have hD (i : V) : ediam (B i) ^ t ≤ ENNReal.ofReal ((4:ℝ)^t * l i^t) := by
      rw [← Real.mul_rpow (by norm_num) (hpos _).le, ← ENNReal.ofReal_rpow_of_nonneg
        (mul_pos four_pos (hpos _)).le ht]
      exact ENNReal.rpow_le_rpow (hdiam i) ht
    change ∑ i, ediam (B (e i))^t ≤ _
    rw [Equiv.sum_comp e (fun i => ediam (B i)^t)]
    apply (Finset.sum_le_sum (fun i _ => hD i)).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (hpos _).le _)), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    convert hcost.le using 2
    exact (Finset.sum_coe_sort V _).trans (part_eq_sum_prefixes _ (fun w => L w ^ t) n).symm

/-- The clopen basis used for selecting cutoffs follows from the same cylinder
covers. A compact real set of dimension less than one contains no interval. -/
theorem disconnected {C J : Type*} {r : ℝ} [Fintype C] [Fintype J]
    (P : Model C J r) {b t : ℝ} (h : P.Valid b) (ht : 0 < t) (ht1 : t < 1) (hr : 0 < r)
    (hr3 : r ≤ 1/3) {p : ℝ} (hp : p < 0) (hlim : Tendsto (fun n : ℕ => Real.log
      (part P.language (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p)) :
    TotallyDisconnectedSpace P.attractor := by
  choose m U _ hcov hweight using fun n : ℕ => small_open_cover P h ht.le hr hr3 hp hlim
    (pow_pos (by norm_num : (0:ℝ) < 1/2) n)
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hμ := Covers.hausdorffMeasure_eq_zero_of_covers ht U hcov hz fun n =>
    (tsum_fintype _).trans_le (hweight n)
  have hlt : dimH P.attractor < 1 := (dimH_le_of_hausdorffMeasure_ne_top (by simp
    [Real.coe_toNNReal t ht.le,hμ])).trans_lt (ENNReal.ofReal_lt_one.mpr ht1)
  refine totallyDisconnectedSpace_subtype_iff.mpr (isTotallyDisconnected_iff_lt.mpr
    fun x _ y _ hxy => ?_)
  by_contra! H
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hxy
  exact hlt.ne (by simpa using Real.dimH_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hz)
    fun z hz => by_contra fun hnot => H z hnot hz : P.attractor ∈ 𝓝 z))

end SmoothDimensionDrop.RecordedCovers
