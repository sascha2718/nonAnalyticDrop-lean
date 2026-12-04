module

public import SmoothDimensionDrop.OpenSetPressure
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! Consequences of the strong separation condition for a system of regular branches:
uniform separation of the first-level images, the open set condition, decay of the partition
sums above the dimension, and positivity of the Hausdorff measure in the dimension. -/

namespace SmoothDimensionDrop.StrongSep

open Set Filter Topology MeasureTheory IntervalGeometry

variable {ι : Type*} [Fintype ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-! ### The open set condition -/

/-- A regular branch maps the open unit interval into itself: its derivative does not vanish,
so it maps neighbourhoods of interior points onto neighbourhoods. -/
theorem mem_Ioo_of_regular {g : ℝ → ℝ} (hg : RegularBranch α g) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : g x ∈ Ioo (0 : ℝ) 1 := by
  have hn : I ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h := ((hg.2.1.contDiffAt hn).hasStrictDerivAt one_ne_zero).map_nhds_eq
    (derivWithin_of_mem_nhds (f := g) hn ▸ hg.2.2.1 x (Ioo_subset_Icc_self hx))
  rw [← interior_Icc, mem_interior_iff_mem_nhds, ← h]
  exact mem_of_superset (image_mem_map hn) (image_subset_iff.2 hg.1)

/-- Under strong separation the first-level images of the attractor are uniformly
separated. -/
theorem separation_constant (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    (hsep : StrongSeparation f K) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, η ≤ |f i x - f j y| := by
  have hc (i : ι) : IsCompact (f i '' K) :=
    hK.isCompact.image_of_continuousOn ((hf i).2.1.continuousOn.mono hK.subset_I)
  obtain ⟨η, h, hη : 0 < η⟩ := (((Set.toFinite {p : ι × ι | p.1 ≠ p.2}).eventually_all.2
    fun p hp => eventually_lt_abs_sub (hc p.1) (hc p.2) (hsep hp)).and self_mem_nhdsWithin).exists
  exact ⟨η, hη, fun i j hij x hx y hy =>
    (h (i, j) hij _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).le⟩

/-- Strong separation implies the open set condition. -/
theorem openSetCondition (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    (hsep : StrongSeparation f K) : OpenSetPressure.OpenSetCondition f := by
  obtain ⟨η, hη, hsepK⟩ := separation_constant hf hK hsep
  have hle (i : ι) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : |f i x - f i y| ≤ |x - y| :=
    (lip_bound (hf i).2.1 hx hy).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hf i).2.2.2.1.le)
  refine ⟨Metric.thickening (η / 3) K ∩ Ioo 0 1, Metric.isOpen_thickening.inter isOpen_Ioo,
    ?_, inter_subset_right.trans Ioo_subset_Icc_self, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hK.nonempty
    exact mem_closure_iff.1 (closure_Ioo (zero_ne_one' ℝ) ▸ hK.subset_I hk) _
      Metric.isOpen_thickening (Metric.self_subset_thickening (by positivity) _ hk)
  · rintro i x ⟨hxK, hx⟩
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hxK
    refine ⟨Metric.mem_thickening_iff.mpr ⟨f i k, hK.wordMap_mem [i] hk, ?_⟩,
      mem_Ioo_of_regular (hf i) hx⟩
    rw [Real.dist_eq] at hxk ⊢
    exact (hle i (Ioo_subset_Icc_self hx) (hK.subset_I hk)).trans_lt hxk
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩ ⟨y, ⟨hyK, hy⟩, hxy⟩
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hxK
    obtain ⟨k', hk', hyk'⟩ := Metric.mem_thickening_iff.mp hyK
    rw [Real.dist_eq] at hxk hyk'
    have h2 := hle j (Ioo_subset_Icc_self hy) (hK.subset_I hk')
    rw [hxy] at h2
    linarith [hsepK i j hij k hk k' hk', abs_sub_le (f i k) (f i x) (f j k'),
      abs_sub_comm (f i k) (f i x), hle i (Ioo_subset_Icc_self hx) (hK.subset_I hk)]

/-! ### Partition sums above the dimension -/

/-- Above the Hausdorff dimension some partition sum is below any positive bound. -/
theorem exists_partition_lt [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) (hsep : StrongSeparation f K) {q : ℝ}
    (hq : dimH K < ENNReal.ofReal q) {c : ℝ} (hc : 0 < c) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q < c := by
  have h := OpenSetPressure.partition_tends_zero hα hf (openSetCondition hf hK hsep) hK hq
  exact ((eventually_gt_atTop 0).and (h.eventually (eventually_lt_nhds hc))).exists

/-! ### Positivity of the Hausdorff measure -/

/-- Expanding maps. Let `E ⊆ K` have diameter at most `d`. Then some map sends `E` into `K`
and satisfies `|x - y| ≤ d / (η / D) |g x - g y|` on `E`, where `η > 0` separates the
first-level images of `K` and `D` is the distortion constant. The map is an inverse branch
of `f_W` for a longest word `W` with `E ⊆ f_W(K)`. -/
theorem expanding_map [Nonempty ι] (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D)
    (hdist : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y|)
    (hsepK : ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, η ≤ |f i x - f j y|)
    {E : Set ℝ} (hE : E ⊆ K) {d : ℝ} (hd : ∀ x ∈ E, ∀ y ∈ E, |x - y| ≤ d) :
    ∃ g : ℝ → ℝ, MapsTo g E K ∧ ∀ x ∈ E, ∀ y ∈ E, |x - y| ≤ d / (η / D) * |g x - g y| := by
  have hC := word_contDiffOn hf
  by_cases hsub : E.Subsingleton
  · exact ⟨id, fun x hx => hE hx, fun x hx y hy => by simp [hsub hx hy]⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := not_subsingleton_iff.mp hsub
  obtain ⟨_, b, _, hb, hb1, hLip, _⟩ := generator_bounds fun i => (hf i).c1Branch
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne)) hb1
  -- No word of length `N` has `E ⊆ f_W(K)`; take a longest word `W` with `E ⊆ f_W(K)`.
  have hN' : ∃ n, ∀ W : List ι, W.length = n → ¬ E ⊆ wordMap f W '' K := by
    refine ⟨N, fun W hl hW => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hW hx₀
    obtain ⟨v, hv, rfl⟩ := hW hy₀
    have h1 := word_distance hf hLip W (hK.subset_I hu) (hK.subset_I hv)
    have h2 : |u - v| ≤ 1 := Real.dist_le_of_mem_Icc_01 (hK.subset_I hu) (hK.subset_I hv)
    rw [hl] at h1
    nlinarith [pow_nonneg hb N]
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hN') fun h =>
    Nat.find_spec hN' [] (by simp [h]) (by simpa using hE)
  obtain ⟨W, hl, hW⟩ : ∃ W : List ι, W.length = n ∧ E ⊆ wordMap f W '' K := by
    simpa using Nat.find_min hN' (by omega : n < Nat.find hN')
  have hmax (i : ι) : ¬ E ⊆ wordMap f (W ++ [i]) '' K :=
    Nat.find_spec hN' _ (by simp [hl, hn])
  -- Two points of `E` in the images of distinct first-level pieces.
  obtain ⟨k₀, hk₀, hx₀e⟩ := hW hx₀
  obtain ⟨i, k₁, hk₁, rfl⟩ := mem_iUnion.mp (hK.eq_iUnion.subset hk₀)
  obtain ⟨y, hyE, hy⟩ := not_subset.mp (hmax i)
  obtain ⟨k₂, hk₂, hk₂e⟩ := hW hyE
  obtain ⟨j, k₃, hk₃, rfl⟩ := mem_iUnion.mp (hK.eq_iUnion.subset hk₂)
  have hij : i ≠ j := by
    rintro rfl
    exact hy ⟨k₃, hk₃, by rw [wordMap_append]; exact hk₂e⟩
  obtain ⟨z, hz, hze⟩ := secant (hC W) ((hf i).1 (hK.subset_I hk₁))
    ((hf j).1 (hK.subset_I hk₃))
  have hWd : η * |derivWithin (wordMap f W) I z| ≤ d := by
    have h := hd _ hx₀ _ hyE
    rw [← hx₀e, ← hk₂e, hze] at h
    nlinarith [hsepK i j hij k₁ hk₁ k₃ hk₃, abs_nonneg (derivWithin (wordMap f W) I z)]
  refine ⟨Function.invFunOn (wordMap f W) K, fun x hx => Function.invFunOn_mem (hW hx),
    fun x hx y hy => ?_⟩
  obtain ⟨z', hz', he⟩ := secant (hC W)
    (hK.subset_I (Function.invFunOn_mem (hW hx))) (hK.subset_I (Function.invFunOn_mem (hW hy)))
  rw [Function.invFunOn_eq (hW hx), Function.invFunOn_eq (hW hy)] at he
  rw [he, div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hη]
  have hΔ := abs_nonneg (Function.invFunOn (wordMap f W) K x - Function.invFunOn (wordMap f W) K y)
  nlinarith [mul_le_mul_of_nonneg_left (hdist W z' hz' z hz) (mul_nonneg hη.le hΔ),
    mul_le_mul_of_nonneg_left hWd (mul_nonneg hD.le hΔ)]

/-- The cylinder sets of a family of maps `g l` defined on pieces `E l` of `K`: the cylinder
of `w` consists of the points of `E (w 0)` whose image under `g (w 0)` lies in the cylinder
of the tail of `w`, and the cylinder of the empty word is `K`. -/
def cylinder {L : Type*} (K : Set ℝ) (E : L → Set ℝ) (g : L → ℝ → ℝ) :
    (n : ℕ) → (Fin n → L) → Set ℝ
  | 0, _ => K
  | n + 1, w => {x | x ∈ E (w 0) ∧ g (w 0) x ∈ cylinder K E g n (Fin.tail w)}

/-- Iterated expanding covers. Let the pieces `E l` cover `K ⊆ I`, and let `g l` map `E l`
into `K` with `|x - y| ≤ c_l |g_l x - g_l y|` on `E l`, where `c_l ≥ 0`. If `t > 0` and
`∑ c_l ^ t < 1` then `μH[t] K = 0`: the cylinders of length `n` cover `K`, have diameters at
most `∏ c_{w_i}`, and `∑_w ∏ c_{w_i} ^ t = (∑ c_l ^ t) ^ n`. -/
theorem hausdorffMeasure_eq_zero_of_expanding {L : Type*} [Fintype L] {K : Set ℝ}
    (hKI : K ⊆ I) (E : L → Set ℝ) (hcov : K ⊆ ⋃ l, E l) (g : L → ℝ → ℝ) (c : L → ℝ)
    (hc0 : ∀ l, 0 ≤ c l) (hmaps : ∀ l, MapsTo (g l) (E l) K)
    (hexp : ∀ l, ∀ x ∈ E l, ∀ y ∈ E l, |x - y| ≤ c l * |g l x - g l y|)
    {t : ℝ} (ht : 0 < t) (hθ : ∑ l, c l ^ t < 1) : Measure.hausdorffMeasure t K = 0 := by
  have hθ0 : 0 ≤ ∑ l, c l ^ t := Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hc0 l) _
  have hcylcov (n : ℕ) : K ⊆ ⋃ w : Fin n → L, cylinder K E g n w := by
    induction n with
    | zero => exact fun x hx => mem_iUnion.mpr ⟨finZeroElim, hx⟩
    | succ n ih =>
      intro x hx
      obtain ⟨l, hl⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨w, hw⟩ := mem_iUnion.mp (ih (hmaps l hl))
      exact mem_iUnion.mpr ⟨Fin.cons l w, hl, hw⟩
  have hed (n : ℕ) (w : Fin n → L) :
      Metric.ediam (cylinder K E g n w) ≤ ENNReal.ofReal (∏ i, c (w i)) := by
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    induction n generalizing x y with
    | zero =>
      rw [Fin.prod_univ_zero]
      exact Real.dist_le_of_mem_Icc_01 (hKI hx) (hKI hy)
    | succ n ih =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      rw [Fin.prod_univ_succ]
      exact (hexp _ x hx1 y hy1).trans
        (mul_le_mul_of_nonneg_left (ih (Fin.tail w) _ hx2 _ hy2) (hc0 _))
  refine Covers.hausdorffMeasure_eq_zero_of_covers ht (cylinder K E g) hcylcov
    (c := fun n => ENNReal.ofReal ((∑ l, c l ^ t) ^ n))
    (by simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ))
    fun n => ?_
  rw [tsum_fintype]
  calc ∑ w : Fin n → L, Metric.ediam (cylinder K E g n w) ^ t
      ≤ ∑ w : Fin n → L, ENNReal.ofReal ((∏ i, c (w i)) ^ t) := by
        gcongr with w
        rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ => hc0 _) ht.le]
        exact ENNReal.rpow_le_rpow (hed n w) ht.le
    _ = ENNReal.ofReal ((∑ l, c l ^ t) ^ n) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ =>
          Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hc0 _) _, Fintype.sum_pow]
        exact congrArg _ (Finset.sum_congr rfl fun w _ =>
          (Real.finsetProd_rpow _ _ (fun i _ => hc0 _) t).symm)

/-- Under strong separation the attractor has positive Hausdorff measure in its dimension. -/
theorem hausdorffMeasure_ne_zero [Nonempty ι] (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) (hsep : StrongSeparation f K) {s : ℝ} (hs : 0 < s)
    (hdim : dimH K = ENNReal.ofReal s) : Measure.hausdorffMeasure s K ≠ 0 := by
  intro h0
  obtain ⟨η, hη, hsepK⟩ := separation_constant hf hK hsep
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have ha : 0 < η / D := div_pos hη hD0
  -- A finite cover with `∑ d_l ^ s < (η / D) ^ s`.
  obtain ⟨T, V, d, hd0, hdV, hcov, hsum⟩ :=
    Implicit.exists_finite_cover hK.isCompact hs h0 (Real.rpow_pos_of_pos ha s)
  let c : T → ℝ := fun l => d l / (η / D)
  have hc0 (l : T) : 0 < c l := div_pos (hd0 l) ha
  have hθs : ∑ l : T, c l ^ s < 1 := by
    rw [← div_lt_one (Real.rpow_pos_of_pos ha s), Finset.sum_div, ← Finset.sum_coe_sort T] at hsum
    exact (Finset.sum_congr rfl fun (l : T) _ => Real.div_rpow (hd0 l).le ha.le s).trans_lt hsum
  -- An exponent `t < s` with `∑ c_l ^ t < 1`.
  have hcont : Continuous fun t : ℝ => ∑ l : T, c l ^ t :=
    continuous_finsetSum _ fun l _ =>
      continuous_const.rpow continuous_id fun _ => Or.inl (hc0 l).ne'
  obtain ⟨t, ⟨ht0, hts⟩, hθt⟩ : ∃ t, t ∈ Ioo 0 s ∧ ∑ l : T, c l ^ t < 1 :=
    ((show ∀ᶠ t in 𝓝[<] s, t ∈ Ioo 0 s from Ioo_mem_nhdsLT hs).and
      (((hcont.tendsto s).eventually (eventually_lt_nhds hθs)).filter_mono
        nhdsWithin_le_nhds)).exists
  -- Expanding maps on the pieces `K ∩ V l`.
  choose g hgK hgexp using fun l : T => expanding_map hf hK hη hD0 hdist hsepK
    (E := K ∩ V l) inter_subset_left fun x hx y hy => hdV l x hx.2 y hy.2
  have hμ := hausdorffMeasure_eq_zero_of_expanding hK.subset_I (fun l : T => K ∩ V l)
    (fun x hx => by
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨l, hl⟩, hx, hxl⟩)
    g c (fun l => (hc0 l).le) hgK hgexp ht0 hθt
  have h := hausdorffMeasure_of_lt_dimH (s := K) (d := t.toNNReal)
    (by rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff hs).2 hts)
  rw [Real.coe_toNNReal _ ht0.le, hμ] at h
  exact ENNReal.zero_ne_top h

end SmoothDimensionDrop.StrongSep
