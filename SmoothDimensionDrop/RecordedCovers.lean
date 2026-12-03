module

public import SmoothDimensionDrop.RecordedStage
public import SmoothDimensionDrop.RecordedBlockSelection
public import SmoothDimensionDrop.Marker
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace SmoothDimensionDrop.RecordedCovers

open Set Filter Topology Metric
open BlockGeometry RecordedStage RecordedPressure
open scoped ENNReal

/-- Negative recorded pressure gives a finite open cover at any prescribed mesh
and total cost. Only prefixes of addresses in the recorded language are counted. -/
theorem small_open_cover {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]
    (P : Model O C J) {b α t : ℝ} (h : P.Valid b) (ht : 0 ≤ t)
    (he : ∀ a, RegularBranch α (P.effective a))
    {p : ℝ} (hp : p < 0) (hlim : Tendsto (fun n : ℕ => Real.log (part P.language
      (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (U : Fin m → Set ℝ), (∀ i, IsOpen (U i)) ∧ P.attractor ⊆ ⋃ i, U i ∧
      (∀ i, ediam (U i) ≤ ENNReal.ofReal ε) ∧ ∑ i, ediam (U i)^t ≤ ENNReal.ofReal ε := by
  classical
  let E := Letter O (J×C)
  let : Nonempty E := ⟨.reset⟩
  obtain ⟨a,c,_,ha,hc,hc1,_,hhi,hlo,_⟩ := IntervalGeometry.generator_bounds he
  let L := fun (w : List E) => intervalLip (wordMap P.effective w)
  have hpos (w : List E) : 0 < L w :=
    (BlockGeometry.wordLip_mem he ha hc hc1.le hlo hhi w).1
  have hbound (w : List E) : L w ≤ b^w.length :=
    Marker.intervalLip_le (fun _ hx _ hy => Model.word_bounds h.recorded_contracts h.nonneg w hx hy)
  let Z := part P.language (fun w => L w ^ t)
  have hZ (n : ℕ) : 0 < Z n := by
    rw [show Z n = _ from part_eq_sum_prefixes ..]
    apply Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hpos _) _)
    let ω : ℕ → Letter O C := fun _ => .reset
    exact ⟨fun i => P.address ω i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,⟨ω,rfl⟩,fun _ => rfl⟩⟩
  have hz := tendsto_zero_of_negative_pressure hZ hlim hp
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt_one
  have hmesh : ∀ᶠ n : ℕ in atTop, 4*b^n < ε :=
    (show Tendsto (fun n : ℕ => 4*b^n) atTop (𝓝 0) by simpa using hb.const_mul 4).eventually_lt_const hε
  have hcost : ∀ᶠ n : ℕ in atTop, (4:ℝ)^t * Z n < ε :=
    (show Tendsto (fun n : ℕ => (4:ℝ)^t*Z n) atTop (𝓝 0) by simpa using hz.const_mul ((4:ℝ)^t)).eventually_lt_const hε
  obtain ⟨n,hmesh,hcost⟩ := (hmesh.and hcost).exists
  let V := prefixes P.language n
  let l (i : V) := L (List.ofFn i.1)
  let B (i : V) := ball (wordMap P.effective (List.ofFn i.1) 0) (2*l i)
  let e := (Fintype.equivFin V).symm
  refine ⟨_,B ∘ e,fun _ => isOpen_ball,?_,?_,?_⟩
  · rintro _ ⟨ω,rfl⟩
    let y := P.address ω
    let i : V := ⟨fun k => y k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,⟨ω,rfl⟩,fun _ => rfl⟩⟩
    apply mem_iUnion.mpr
    refine ⟨e.symm i,?_⟩
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rw [P.project_address h]
    have hw := Model.project_drop_word h.recorded_contracts h.nonneg h.lt_one y 0 n
    simp only [Nat.zero_add] at hw
    have htI := project_mem h.recorded_contracts h.nonneg h.lt_one (Model.drop y n)
    have heq : Model.drop y 0 = y := by ext j; simp [Model.drop]
    rw [heq] at hw
    change dist (project P.effective y) _ < 2*l i
    rw [hw,Real.dist_eq]
    have hval := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn he (List.ofFn i.1)) htI
      (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
    have htail : |project P.effective (Model.drop y n)-0| ≤ 1 := by
      rw [sub_zero,abs_of_nonneg htI.1]; exact htI.2
    have hi : 0 < l i := hpos _
    exact (hval.trans ((mul_le_mul_of_nonneg_left htail hi.le).trans_eq (mul_one _))).trans_lt (by linarith)
  · intro i
    have hD : ediam (B (e i)) ≤ ENNReal.ofReal (4*l (e i)) := by
      apply ediam_le
      intro x hx y hy
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((dist_triangle_right x y _).trans (by
        have H := (mem_ball.mp hx).le; have H' := (mem_ball.mp hy).le
        linarith))
    apply hD.trans (ENNReal.ofReal_le_ofReal ?_)
    have hl := hbound (List.ofFn (e i).1)
    simp only [List.length_ofFn] at hl
    dsimp [l]; linarith
  · have hD (i : V) : ediam (B i) ^ t ≤ ENNReal.ofReal ((4:ℝ)^t * l i^t) := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (hpos _).le,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hpos (List.ofFn i.1)).le) ht]
      apply ENNReal.rpow_le_rpow _ ht
      apply ediam_le
      intro x hx y hy
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((dist_triangle_right x y _).trans (by
        have H := (mem_ball.mp hx).le; have H' := (mem_ball.mp hy).le
        linarith))
    change ∑ i, ediam (B (e i))^t ≤ _
    rw [Equiv.sum_comp e (fun i => ediam (B i)^t)]
    apply (Finset.sum_le_sum (fun i _ => hD i)).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (hpos _).le _)), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    convert hcost.le using 2
    dsimp [Z]
    rw [part_eq_sum_prefixes]
    exact Finset.sum_coe_sort V (fun i => L (List.ofFn i)^t)
/-- The clopen basis used for selecting cutoffs follows from the same cylinder
covers. A compact real set of dimension less than one contains no interval. -/
theorem disconnected {O C J : Type*} [Fintype O] [Fintype C] [Fintype J]
    (P : Model O C J) {b α t : ℝ} (h : P.Valid b) (ht : 0 ≤ t) (ht1 : t < 1)
    (he : ∀ a, RegularBranch α (P.effective a))
    {p : ℝ} (hp : p < 0) (hlim : Tendsto (fun n : ℕ => Real.log (part P.language
      (fun w => intervalLip (wordMap P.effective w)^t) n)/n) atTop (𝓝 p)) :
    TotallyDisconnectedSpace P.attractor := by
  choose m U _ hcov hdiam hweight using fun n : ℕ => small_open_cover P h ht he hp hlim
    (pow_pos (by norm_num : (0:ℝ) < 1/2) n)
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hμ := Limit.measure_zero_of_covers U hz hz hdiam hcov hweight
  have hd : dimH P.attractor ≤ (t.toNNReal : ℝ≥0∞) := by
    apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal t ht,hμ]
    exact ENNReal.zero_ne_top
  have hlt : dimH P.attractor < 1 := hd.trans_lt (by
    exact ENNReal.ofReal_lt_one.mpr ht1)
  apply (Topology.IsEmbedding.isTotallyDisconnected_range (f := ((↑) : P.attractor → ℝ)) Topology.IsEmbedding.subtypeVal).mp
  rw [Subtype.range_coe]
  apply isTotallyDisconnected_iff_lt.mpr
  intro x hx y hy hxy
  by_contra! H
  have sub : Ioo x y ⊆ P.attractor := fun z hz => by_contra fun hnot => H z hnot hz
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hxy
  have hdim := Real.dimH_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hz) sub)
  simp at hdim
  exact hlt.ne hdim

end SmoothDimensionDrop.RecordedCovers
