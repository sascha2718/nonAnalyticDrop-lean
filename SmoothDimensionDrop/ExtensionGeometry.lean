module

public import SmoothDimensionDrop.DimensionStability
public import Mathlib.Topology.MetricSpace.Perfect

@[expose] public section

/-! Invariant sets, the feasible gap and stability of open covers in the extension. -/

namespace SmoothDimensionDrop.ExtensionGeometry

open Set Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

private theorem unit_dist {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : dist x y ≤ 1 := by
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩

theorem exists_attractor [Finite ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i)) :
    ∃ K, IsAttractor f K := by
  let i : ι := Classical.choice inferInstance
  obtain ⟨p,hp,he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (hf i).2.1.continuousOn zero_le_one (hf i).1
  let V := Set.range fun w : List ι => wordMap f w p
  have hsub : V ⊆ I := fun _ ⟨w,hw⟩ => hw ▸ IntervalGeometry.word_mapsTo hf w hp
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
           closure_minimal (image_mono subset_closure) (hcomp.image_of_continuousOn (hc j)).isClosed
  · refine iUnion_subset fun j => (hc j).image_closure.trans (closure_mono ?_)
    exact (subset_iUnion (fun i => f i '' V) j).trans hV.symm.subset

/-- Every closed invariant set contains the attractor, also for a subsystem of a
larger labelled system. -/
theorem subset_of_invariant [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {K S : Set ℝ} (hK : IsAttractor f K) (hc : IsClosed S) (hS : S.Nonempty)
    (hSI : S ⊆ I) (hm : ∀ i, MapsTo (f i) S S) : K ⊆ S := by
  obtain ⟨_,b,_,_,hb,hb1,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  obtain ⟨z,hz⟩ := hS
  have hword (w : List ι) : MapsTo (wordMap f w) S S := by
    induction w with
    | nil => exact mapsTo_id _
    | cons i w ih => exact (hm i).comp ih
  intro x hx
  choose w hw y hy he using fun n => hK.exists_word n hx
  apply hc.mem_of_tendsto (b := atTop) (f := fun n => wordMap f (w n) z) _ (Eventually.of_forall fun n => hword _ hz)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => show dist (wordMap f (w n) z) x ≤ b ^ n from ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb1)
  rw [← he n, Real.dist_eq]
  have H := IntervalGeometry.word_distance hf hb hLip (w n) (hSI hz) (hK.subset_I (hy n))
  rw [hw n] at H
  have hd : |z-y n| ≤ 1 := by simpa [Real.dist_eq] using unit_dist (hSI hz) (hK.subset_I (hy n))
  exact H.trans ((mul_le_mul_of_nonneg_left hd (pow_nonneg hb n)).trans_eq (mul_one _))

theorem attractor_unique [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {K L : Set ℝ} (hK : IsAttractor f K) (hL : IsAttractor f L) : K = L :=
  Subset.antisymm (subset_of_invariant hf hK hL.isCompact.isClosed hL.nonempty hL.subset_I
    (fun i _ hy => hL.wordMap_mem [i] hy)) (subset_of_invariant hf hL hK.isCompact.isClosed
      hK.nonempty hK.subset_I (fun i _ hy => hK.wordMap_mem [i] hy))

/-- An open cover of the attractor persists for nearby generators. -/
theorem open_cover_persists [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {K O : Set ℝ} (hK : IsAttractor f K) (ho : IsOpen O) (hKO : K ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch α (g i)) → Stages.Within g f δ →
      ∀ K', IsAttractor g K' → K' ⊆ O := by
  obtain ⟨ε,hε,ht⟩ := hK.isCompact.exists_thickening_subset_open ho hKO
  obtain ⟨_,b,_,_,hb,hb1,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hb1
  choose d hd hcont using fun w : Fin n → ι => DimensionStability.word_continuous hf (List.ofFn w) (half_pos hε)
  classical
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  obtain ⟨j,_,heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  refine ⟨δ, by rw [show δ = d j from heq]; exact hd _,?_⟩
  intro g hg hgf K' hK' x hx
  obtain ⟨w,hw,y,hy,rfl⟩ := hK'.exists_word n hx
  obtain ⟨z,hz⟩ := hK.nonempty
  subst n
  have hword := hcont w.get g hg
    (fun j x hx => ⟨(hgf j x hx).1.trans (Finset.inf'_le d (Finset.mem_univ _)),
      (hgf j x hx).2.trans (Finset.inf'_le d (Finset.mem_univ _))⟩) y (hK'.subset_I hy)
  simp only [List.ofFn_get] at hword
  apply ht
  apply mem_thickening_iff.mpr
  refine ⟨_,hK.wordMap_mem w hz,?_⟩
  apply (dist_triangle _ (wordMap f w y) _).trans_lt
  rw [Real.dist_eq,Real.dist_eq]
  have hdist := IntervalGeometry.word_distance hf hb hLip w (hK'.subset_I hy) (hK.subset_I hz)
  have hunit : |y-z| ≤ 1 := by simpa [Real.dist_eq] using unit_dist (hK'.subset_I hy) (hK.subset_I hz)
  linarith [hword.1, hdist.trans (mul_le_mul_of_nonneg_left hunit (pow_nonneg hb w.length))]

/-- A feasible open set has a gap as close as desired to the original attractor. -/
theorem feasible_gap [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    (hOSC : OpenSetCondition f) {K : Set ℝ} (hK : IsAttractor f K) (hd : dimH K < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Set ℝ) (a R : ℝ), IsOpen V ∧ V ⊆ Ioo 0 1 ∧ V ⊆ thickening δ K ∧
      (∀ i, MapsTo (f i) V V) ∧ Pairwise (fun i j => Disjoint (f i '' V) (f j '' V)) ∧
      0 < R ∧ closedBall a R ⊆ V \ ⋃ i, f i '' closure V := by
  obtain ⟨O,ho,hO,hOI,hm,hdis⟩ := hOSC
  have hsub : closure O ⊆ I := closure_minimal (hOI.trans Ioo_subset_Icc_self) isClosed_Icc
  have inv_closure {S : Set ℝ} (hSI : closure S ⊆ I) (hinv : ∀ i, MapsTo (f i) S S) (i : ι) :
      MapsTo (f i) (closure S) (closure S) :=
    mapsTo_iff_image_subset.mpr (((hf i).2.1.continuousOn.mono hSI).image_closure.trans
      (closure_mono (hinv i).image_subset))
  have hKcl := subset_of_invariant hf hK isClosed_closure (hO.mono subset_closure) hsub (inv_closure hsub hm)
  let V := O ∩ thickening δ K
  have hV : IsOpen V := ho.inter isOpen_thickening
  have hVne : V.Nonempty := by
    obtain ⟨x,hx⟩ := hK.nonempty
    have hopen := isOpen_thickening.mem_nhds ((self_subset_thickening hδ K) hx)
    obtain ⟨z,hzδ,hzO⟩ := mem_closure_iff_nhds.mp (hKcl hx) _ hopen
    exact ⟨z,hzO,hzδ⟩
  have hvi : closure V ⊆ I := (closure_mono inter_subset_left).trans hsub
  have him (i : ι) : MapsTo (f i) V V := by
    intro x hx
    obtain ⟨z,hz,hdx⟩ := mem_thickening_iff.mp hx.2
    refine ⟨hm i hx.1, mem_thickening_iff.mpr ⟨f i z,hK.wordMap_mem [i] hz,?_⟩⟩
    rw [Real.dist_eq] at hdx ⊢
    have H := IntervalGeometry.lip_bound (hf i).2.1 (hsub (subset_closure hx.1)) (hK.subset_I hz)
    exact H.trans_lt ((mul_le_mul_of_nonneg_right (hf i).2.2.2.1.le (abs_nonneg _)).trans_lt (by simpa using hdx))
  have hvc := isCompact_Icc.of_isClosed_subset isClosed_closure hvi
  let A := ⋃ i, f i '' closure V
  have hA : IsCompact A := isCompact_iUnion fun i => hvc.image_of_continuousOn ((hf i).2.1.continuousOn.mono hvi)
  have hgap : (V \ A).Nonempty := by
    by_contra! H
    have hvA : V ⊆ A := by
      intro z hz; by_contra h; exact (show z ∉ V \ A by simp [H]) ⟨hz,h⟩
    have hsame : IsAttractor f (closure V) :=
      ⟨hVne.mono subset_closure,hvc,hvi,Subset.antisymm (closure_minimal hvA hA.isClosed)
        (iUnion_subset fun i => (inv_closure hvi him i).image_subset)⟩
    have hint : (interior K).Nonempty := by
      rw [← attractor_unique hf hsame hK]
      exact hVne.mono (hV.subset_interior_iff.mpr subset_closure)
    exact hd.not_ge (by simp [Real.dimH_of_nonempty_interior hint])
  obtain ⟨a,ha⟩ := hgap
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp ((hV.sdiff hA.isClosed).mem_nhds ha)
  exact ⟨V,a,R/2,hV,inter_subset_left.trans hOI,inter_subset_right,him,
    fun _ _ hij => (hdis hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left),
    half_pos hR,(closedBall_subset_ball (half_lt_self hR)).trans hB⟩

end SmoothDimensionDrop.ExtensionGeometry
