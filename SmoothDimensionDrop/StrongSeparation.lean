module

public import SmoothDimensionDrop.OpenSetPressure
public import SmoothDimensionDrop.PressureFunction

@[expose] public section

/-! Consequences of the strong separation condition for a system of regular branches:
the open set condition, decay of the partition sums above the dimension, and positivity
of the Hausdorff measure in the dimension. -/

namespace SmoothDimensionDrop.StrongSep

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} {f : ι → ℝ → ℝ} {K : Set ℝ}

/-! ### Elementary facts on regular branches -/

/-- The interval Lipschitz constant of a `C¹` map of `I` is nonnegative. -/
theorem intervalLip_nonneg_of_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g I) :
    0 ≤ intervalLip g := by
  have h := IntervalGeometry.lip_bound hg (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩
    ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- A regular branch does not increase distances in `I`. -/
theorem abs_sub_le_of_regular {g : ℝ → ℝ} (hg : RegularBranch α g) {x y : ℝ} (hx : x ∈ I)
    (hy : y ∈ I) : |g x - g y| ≤ |x - y| :=
  (IntervalGeometry.lip_bound hg.2.1 hx hy).trans
    (mul_le_of_le_one_left (abs_nonneg _) hg.2.2.2.1.le)

/-- A regular branch maps the open unit interval into itself: at an interior point where it
attained the value `0` or `1` its derivative would vanish. -/
theorem mem_Ioo_of_regular {g : ℝ → ℝ} (hg : RegularBranch α g) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : g x ∈ Ioo (0 : ℝ) 1 := by
  have hxI : x ∈ I := Ioo_subset_Icc_self hx
  have hn : I ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd : HasDerivAt g (derivWithin g I x) x :=
    ((hg.2.1.differentiableOn one_ne_zero x hxI).hasDerivWithinAt).hasDerivAt hn
  have hgx := hg.1 hxI
  refine ⟨lt_of_le_of_ne hgx.1 fun h => hg.2.2.1 x hxI ?_,
    lt_of_le_of_ne hgx.2 fun h => hg.2.2.1 x hxI ?_⟩
  · refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
    filter_upwards [hn] with y hy
    rw [← h]
    exact (hg.1 hy).1
  · refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
    filter_upwards [hn] with y hy
    rw [h]
    exact (hg.1 hy).2

/-- Under strong separation the first-level images of the attractor are uniformly
separated. -/
theorem separation_constant (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    (hsep : StrongSeparation f K) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, η ≤ |f i x - f j y| := by
  have hc (i : ι) : IsCompact (f i '' K) :=
    hK.isCompact.image_of_continuousOn ((hf i).2.1.continuousOn.mono hK.subset_I)
  have h (i j : ι) : ∃ r : ℝ, 0 < r ∧ (i ≠ j → ∀ x ∈ K, ∀ y ∈ K, r ≤ |f i x - f j y|) := by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => (h hij).elim⟩
    obtain ⟨r, hr, hr'⟩ := Metric.exists_pos_forall_lt_edist (hc i) (hc j).isClosed (hsep hij)
    refine ⟨r, hr, fun _ x hx y hy => ?_⟩
    have h1 := hr' _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)] at h1
    exact h1.le
  choose r hr hr' using h
  obtain ⟨p, hp⟩ := Finite.exists_min fun p : ι × ι => r p.1 p.2
  exact ⟨r p.1 p.2, hr _ _, fun i j hij x hx y hy => (hp (i, j)).trans (hr' i j hij x hx y hy)⟩

/-- Bounded distortion in the form `‖f_w‖ |x - y| ≤ D |f_w x - f_w y|` on `I`. -/
theorem distortion_bound (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w x, x ∈ I → ∀ y ∈ I,
      intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y| := by
  obtain ⟨D, hD, hc⟩ := IntervalGeometry.bounded_distortion hα hf
  refine ⟨D, hD, fun w x hx y hy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hx hy
  rw [hz', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold intervalLip
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
    obtain ⟨c, hc', he⟩ :=
      IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hp hq
    rw [he, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hpq))]
    exact hc w c hc' z hz

/-! ### The open set condition -/

/-- Strong separation implies the open set condition. -/
theorem openSetCondition (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K)
    (hsep : StrongSeparation f K) : OpenSetCondition f := by
  obtain ⟨η, hη, hsepK⟩ := separation_constant hf hK hsep
  have hρ : 0 < η / 3 := by positivity
  refine ⟨Ioo 0 1 ∩ Metric.thickening (η / 3) K, isOpen_Ioo.inter Metric.isOpen_thickening,
    ?_, inter_subset_left, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hK.nonempty
    have hcl : k ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact hK.subset_I hk
    obtain ⟨y, hy, hky⟩ := Metric.mem_closure_iff.mp hcl _ hρ
    exact ⟨y, hy, Metric.mem_thickening_iff.mpr ⟨k, hk, by rw [dist_comm]; exact hky⟩⟩
  · rintro i x ⟨hx, hxK⟩
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hxK
    refine ⟨mem_Ioo_of_regular (hf i) hx,
      Metric.mem_thickening_iff.mpr ⟨f i k, hK.wordMap_mem [i] hk, ?_⟩⟩
    rw [Real.dist_eq] at hxk ⊢
    exact (abs_sub_le_of_regular (hf i) (Ioo_subset_Icc_self hx) (hK.subset_I hk)).trans_lt hxk
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, hxK⟩, rfl⟩ ⟨y, ⟨hy, hyK⟩, hxy⟩
    obtain ⟨k, hk, hxk⟩ := Metric.mem_thickening_iff.mp hxK
    obtain ⟨k', hk', hyk'⟩ := Metric.mem_thickening_iff.mp hyK
    rw [Real.dist_eq] at hxk hyk'
    have h1 := abs_sub_le_of_regular (hf i) (hK.subset_I hk) (Ioo_subset_Icc_self hx)
    have h2 := abs_sub_le_of_regular (hf j) (Ioo_subset_Icc_self hy) (hK.subset_I hk')
    have h3 := hsepK i j hij k hk k' hk'
    have h4 := abs_sub_le (f i k) (f i x) (f j k')
    rw [hxy] at h2
    rw [abs_sub_comm k x] at h1
    linarith

/-! ### Partition sums above the dimension -/

/-- Above the Hausdorff dimension some partition sum is below any positive bound. -/
theorem exists_partition_lt (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) (hsep : StrongSeparation f K) {q : ℝ}
    (hq : dimH K < ENNReal.ofReal q) {c : ℝ} (hc : 0 < c) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∑ u : Fin ℓ → ι, intervalLip (wordMap f (List.ofFn u)) ^ q < c := by
  have h := OpenSetPressure.partition_tends_zero hα hf (openSetCondition hf hK hsep) hK hq
  exact ((eventually_gt_atTop 0).and (h.eventually (eventually_lt_nhds hc))).exists

/-- A set of positive Hausdorff dimension is infinite. -/
theorem infinite_of_dimH {s : ℝ} (hs : 0 < s) (hdim : dimH K = ENNReal.ofReal s) :
    K.Infinite := by
  intro hfin
  rw [hfin.dimH_zero, eq_comm, ENNReal.ofReal_eq_zero] at hdim
  linarith

/-! ### Positivity of the Hausdorff measure -/

/-- Expanding maps. Let `E ⊆ K` have diameter at most `d`. Then some map sends `E` into `K`
and expands distances on `E` by the factor `(η / D) / d`, where `η` separates the
first-level images of `K` and `D` is the distortion constant. The map is an inverse branch
of `f_W` for a longest word `W` with `E ⊆ f_W(K)`. -/
theorem expanding_map (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K) {η D : ℝ}
    (hη : 0 ≤ η) (hD : 0 < D)
    (hdist : ∀ w x, x ∈ I → ∀ y ∈ I,
      intervalLip (wordMap f w) * |x - y| ≤ D * |wordMap f w x - wordMap f w y|)
    (hsepK : ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, η ≤ |f i x - f j y|)
    {E : Set ℝ} (hE : E ⊆ K) {d : ℝ} (hd : ∀ x ∈ E, ∀ y ∈ E, |x - y| ≤ d) :
    ∃ g : ℝ → ℝ, MapsTo g E K ∧ ∀ x ∈ E, ∀ y ∈ E, η / D * |x - y| ≤ d * |g x - g y| := by
  by_cases hsub : E.Subsingleton
  · refine ⟨id, fun x hx => hE hx, fun x hx y hy => ?_⟩
    rw [hsub hx hy]
    simp
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := not_subsingleton_iff.mp hsub
  obtain ⟨_, b, _, _, hb, hb1, _, hLip, _, _⟩ := IntervalGeometry.generator_bounds hf
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne)) hb1
  have hbound : ∀ W : List ι, E ⊆ wordMap f W '' K → W.length < N := by
    intro W hW
    by_contra hle
    obtain ⟨u, hu, hux⟩ := hW hx₀
    obtain ⟨v, hv, hvy⟩ := hW hy₀
    have huI := hK.subset_I hu
    have hvI := hK.subset_I hv
    have h1 := IntervalGeometry.word_distance hf hb hLip W huI hvI
    have h2 : |u - v| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [huI.2, hvI.1], by linarith [hvI.2, huI.1]⟩
    have h3 : b ^ W.length ≤ b ^ N := pow_le_pow_of_le_one hb hb1.le (not_lt.mp hle)
    rw [hux, hvy] at h1
    have h4 := (mul_le_of_le_one_right (pow_nonneg hb _) h2).trans h3
    linarith
  obtain ⟨W, hW, hmax⟩ : ∃ W : List ι, E ⊆ wordMap f W '' K ∧
      ∀ i, ¬ E ⊆ wordMap f (W ++ [i]) '' K := by
    by_contra hcon
    simp only [not_exists, not_and, not_forall, not_not] at hcon
    have hall : ∀ n : ℕ, ∃ W : List ι, W.length = n ∧ E ⊆ wordMap f W '' K := by
      intro n
      induction n with
      | zero => exact ⟨[], rfl, by rw [wordMap_nil, image_id]; exact hE⟩
      | succ n ih =>
        obtain ⟨W, hl, hW⟩ := ih
        obtain ⟨i, hi⟩ := hcon W hW
        exact ⟨W ++ [i], by simp [hl], hi⟩
    obtain ⟨W, hl, hW⟩ := hall N
    exact (hbound W hW).ne hl
  have hWd : intervalLip (wordMap f W) * η ≤ D * d := by
    obtain ⟨k₀, hk₀, hx₀e⟩ := hW hx₀
    obtain ⟨i, k₁, hk₁, rfl⟩ := mem_iUnion.mp (hK.eq_iUnion.subset hk₀)
    obtain ⟨y, hyE, hy⟩ := not_subset.mp (hmax i)
    obtain ⟨k₂, hk₂, hk₂e⟩ := hW hyE
    obtain ⟨j, k₃, hk₃, rfl⟩ := mem_iUnion.mp (hK.eq_iUnion.subset hk₂)
    have hij : i ≠ j := by
      rintro rfl
      exact hy ⟨k₃, hk₃, by rw [wordMap_append]; exact hk₂e⟩
    have h1 := hsepK i j hij k₁ hk₁ k₃ hk₃
    have h2 := hdist W (f i k₁) ((hf i).1 (hK.subset_I hk₁)) (f j k₃)
      ((hf j).1 (hK.subset_I hk₃))
    have h3 := hd _ hx₀ _ hyE
    rw [← hx₀e, ← hk₂e] at h3
    have hL := intervalLip_nonneg_of_contDiffOn (IntervalGeometry.word_contDiffOn hf W)
    calc intervalLip (wordMap f W) * η
        ≤ intervalLip (wordMap f W) * |f i k₁ - f j k₃| := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ D * |wordMap f W (f i k₁) - wordMap f W (f j k₃)| := h2
      _ ≤ D * d := mul_le_mul_of_nonneg_left h3 hD.le
  refine ⟨Function.invFunOn (wordMap f W) K, fun x hx => Function.invFunOn_mem (hW hx),
    fun x hx y hy => ?_⟩
  have hgx := Function.invFunOn_mem (hW hx)
  have hgy := Function.invFunOn_mem (hW hy)
  have hl := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf W)
    (hK.subset_I hgx) (hK.subset_I hgy)
  rw [Function.invFunOn_eq (hW hx), Function.invFunOn_eq (hW hy)] at hl
  calc η / D * |x - y|
      ≤ η / D * (intervalLip (wordMap f W) *
          |Function.invFunOn (wordMap f W) K x - Function.invFunOn (wordMap f W) K y|) :=
        mul_le_mul_of_nonneg_left hl (div_nonneg hη hD.le)
    _ = intervalLip (wordMap f W) * η / D *
          |Function.invFunOn (wordMap f W) K x - Function.invFunOn (wordMap f W) K y| := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mpr (by linarith)) (abs_nonneg _)

/-- Finite covers of small cost. If a compact set `E` has `μH[s] E = 0` with `s > 0`, then
for every `κ > 0` it is covered by finitely many sets `V l` of diameters at most `d l > 0`
with `∑ d_l ^ s < κ`. The sets `V l` are open enlargements of the sets of a countable cover
of small cost. -/
theorem exists_finite_cover {E : Set ℝ} (hEc : IsCompact E) {s : ℝ} (hs : 0 < s)
    (h0 : Measure.hausdorffMeasure s E = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (T : Finset ℕ) (V : ℕ → Set ℝ) (d : ℕ → ℝ), (∀ l, 0 < d l) ∧
      (∀ l, ∀ x ∈ V l, ∀ y ∈ V l, |x - y| ≤ d l) ∧ E ⊆ (⋃ l ∈ T, V l) ∧
      ∑ l ∈ T, d l ^ s < κ := by
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = κ / (2 ^ s + 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ' := by rw [hκ']; positivity
  -- A countable cover of `E` by sets of diameter at most `1` with `∑ diam ^ s < κ'`.
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 : ⨅ (U : ℕ → Set ℝ) (_ : E ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ 1),
      ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s < ENNReal.ofReal κ' := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_pos.mpr hκ0)
    calc _ ≤ ⨆ (r : ℝ≥0∞) (_ : 0 < r),
          ⨅ (U : ℕ → Set ℝ) (_ : E ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ r),
            ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s :=
          le_iSup₂_of_le (1 : ℝ≥0∞) one_pos le_rfl
      _ = 0 := h0
  obtain ⟨U, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨hUcov, h3⟩ := iInf_lt_iff.mp h2
  obtain ⟨hUdiam, hUsum⟩ := iInf_lt_iff.mp h3
  -- Small positive errors `ε' n` with `∑ ε' n < κ'`.
  obtain ⟨ε', hε'0, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hκ0).ne' ℕ
  -- Open neighbourhoods of the sets `U n`, of diameter at most `d n > 0`.
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun n => (Metric.ediam (U n)).toReal := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun n => max (2 * D n) ((ε' n : ℝ) ^ s⁻¹) :=
    ⟨_, rfl⟩
  have hD0 : ∀ n, 0 ≤ D n := fun n => by rw [hD]; exact ENNReal.toReal_nonneg
  have hd0 : ∀ n, 0 < d n := fun n => by
    rw [hd]
    exact lt_max_of_lt_right (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hε'0 n)) _)
  have hDd : ∀ n, 2 * D n ≤ d n := fun n => by rw [hd]; exact le_max_left _ _
  have hV : ∀ n, ∀ x ∈ Metric.thickening (d n / 4) (U n),
      ∀ y ∈ Metric.thickening (d n / 4) (U n), |x - y| ≤ d n := by
    intro n x hx y hy
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y', hy', hyy'⟩ := Metric.mem_thickening_iff.mp hy
    have hxy' : dist x' y' ≤ D n := by
      rw [hD, dist_edist]
      exact ENNReal.toReal_mono ((hUdiam n).trans_lt ENNReal.one_lt_top).ne
        (Metric.edist_le_ediam_of_mem hx' hy')
    have := dist_triangle4 x x' y' y
    rw [dist_comm y' y] at this
    rw [← Real.dist_eq]
    linarith [hDd n]
  have hcovV : E ⊆ ⋃ n, Metric.thickening (d n / 4) (U n) := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hUcov hx)
    exact mem_iUnion.mpr ⟨n, Metric.self_subset_thickening (by linarith [hd0 n]) _ hn⟩
  obtain ⟨T, hT⟩ := hEc.elim_finite_subcover _ (fun n => Metric.isOpen_thickening) hcovV
  refine ⟨T, fun n => Metric.thickening (d n / 4) (U n), d, hd0, hV, hT, ?_⟩
  -- Comparison of `d n ^ s` with the terms of the countable sum.
  have hpt : ∀ n, ENNReal.ofReal (d n ^ s) ≤
      ENNReal.ofReal (2 ^ s) * (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) + ε' n := by
    intro n
    have hDt : ENNReal.ofReal (D n ^ s) ≤ ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s := by
      rcases (U n).eq_empty_or_nonempty with he | hne
      · simp [hD, he, Real.zero_rpow hs.ne']
      · rw [iSup_pos hne, hD]
        dsimp only
        rw [ENNReal.toReal_rpow]
        exact ENNReal.ofReal_toReal_le
    have hreal : d n ^ s ≤ 2 ^ s * D n ^ s + ε' n := by
      have he : ((ε' n : ℝ) ^ s⁻¹) ^ s = ε' n :=
        Real.rpow_inv_rpow (NNReal.coe_nonneg _) hs.ne'
      have hε0 : (0 : ℝ) ≤ ε' n := NNReal.coe_nonneg _
      have h2D : 0 ≤ 2 ^ s * D n ^ s := by have := hD0 n; positivity
      rcases le_total (2 * D n) ((ε' n : ℝ) ^ s⁻¹) with hle | hle
      · rw [hd]
        simp only
        rw [max_eq_right hle, he]
        linarith
      · rw [hd]
        simp only
        rw [max_eq_left hle, Real.mul_rpow (by norm_num) (hD0 n)]
        linarith
    calc ENNReal.ofReal (d n ^ s)
        ≤ ENNReal.ofReal (2 ^ s * D n ^ s + ε' n) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (D n ^ s) + ε' n := by
          have := hD0 n
          rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by gcongr
  have hsum : ENNReal.ofReal (∑ l ∈ T, d l ^ s) ≤
      ENNReal.ofReal (2 ^ s) * ENNReal.ofReal κ' + ENNReal.ofReal κ' :=
    calc ENNReal.ofReal (∑ l ∈ T, d l ^ s)
        = ∑ l ∈ T, ENNReal.ofReal (d l ^ s) :=
          ENNReal.ofReal_sum_of_nonneg fun l _ => by have := hd0 l; positivity
      _ ≤ ∑' n, ENNReal.ofReal (d n ^ s) := ENNReal.sum_le_tsum T
      _ ≤ ∑' n, (ENNReal.ofReal (2 ^ s) *
            (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) + ε' n) :=
          ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal (2 ^ s) *
            ∑' n, (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) +
            ∑' n, (ε' n : ℝ≥0∞) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 ^ s) * ENNReal.ofReal κ' + ENNReal.ofReal κ' :=
          add_le_add (mul_le_mul_right hUsum.le _) hε'sum.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hκ0.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hlt : 2 ^ s * κ' + κ' < κ := by
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    rw [show 2 ^ s * κ' + κ' = κ * ((2 ^ s + 1) / (2 ^ s + 2)) by rw [hκ']; field_simp]
    exact mul_lt_of_lt_one_right hκ ((div_lt_one (by positivity)).mpr (by linarith))
  linarith

/-- The cylinder sets of a family of maps `g l` defined on pieces `E l` of `K`: the cylinder
of `w` consists of the points of `E (w 0)` whose image under `g (w 0)` lies in the cylinder
of the tail of `w`, and the cylinder of the empty word is `K`. -/
def cylinder {L : Type*} (K : Set ℝ) (E : L → Set ℝ) (g : L → ℝ → ℝ) :
    (n : ℕ) → (Fin n → L) → Set ℝ
  | 0, _ => K
  | n + 1, w => {x | x ∈ E (w 0) ∧ g (w 0) x ∈ cylinder K E g n (Fin.tail w)}

/-- Membership in a cylinder of positive length. -/
theorem mem_cylinder_succ {L : Type*} {K : Set ℝ} {E : L → Set ℝ} {g : L → ℝ → ℝ} {n : ℕ}
    {w : Fin (n + 1) → L} {x : ℝ} :
    x ∈ cylinder K E g (n + 1) w ↔ x ∈ E (w 0) ∧ g (w 0) x ∈ cylinder K E g n (Fin.tail w) :=
  Iff.rfl

/-- Iterated expanding covers. Let the pieces `E l` cover `K ⊆ I`, and let `g l` map `E l`
into `K` with `|x - y| ≤ c_l |g_l x - g_l y|` on `E l`, where `0 ≤ c_l < 1`. If
`∑ c_l ^ t < 1` then `μH[t] K = 0`: the cylinders of length `n` cover `K`, have diameters at
most `∏ c_{w_i}`, and `∑_w ∏ c_{w_i} ^ t = (∑ c_l ^ t) ^ n`. -/
theorem hausdorffMeasure_eq_zero_of_expanding {L : Type*} [Fintype L] {K : Set ℝ}
    (hKI : K ⊆ I) (E : L → Set ℝ) (hcov : K ⊆ ⋃ l, E l) (g : L → ℝ → ℝ) (c : L → ℝ)
    (hc0 : ∀ l, 0 ≤ c l) (hc1 : ∀ l, c l < 1) (hmaps : ∀ l, MapsTo (g l) (E l) K)
    (hexp : ∀ l, ∀ x ∈ E l, ∀ y ∈ E l, |x - y| ≤ c l * |g l x - g l y|)
    {t : ℝ} (ht : 0 ≤ t) (hθ : ∑ l, c l ^ t < 1) : Measure.hausdorffMeasure t K = 0 := by
  have hcylcov : ∀ n, K ⊆ ⋃ w : Fin n → L, cylinder K E g n w := by
    intro n
    induction n with
    | zero => exact fun x hx => mem_iUnion.mpr ⟨finZeroElim, hx⟩
    | succ n ih =>
      intro x hx
      obtain ⟨l, hl⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨w, hw⟩ := mem_iUnion.mp (ih (hmaps l hl))
      refine mem_iUnion.mpr ⟨Fin.cons l w, mem_cylinder_succ.mpr ?_⟩
      simp only [Fin.cons_zero, Fin.tail_cons]
      exact ⟨hl, hw⟩
  have hdiam : ∀ n (w : Fin n → L), ∀ x ∈ cylinder K E g n w, ∀ y ∈ cylinder K E g n w,
      |x - y| ≤ ∏ i, c (w i) := by
    intro n
    induction n with
    | zero =>
      intro w x hx y hy
      have hx' := hKI hx
      have hy' := hKI hy
      rw [Fin.prod_univ_zero]
      exact abs_sub_le_iff.mpr ⟨by linarith [hx'.2, hy'.1], by linarith [hy'.2, hx'.1]⟩
    | succ n ih =>
      intro w x hx y hy
      obtain ⟨hx1, hx2⟩ := mem_cylinder_succ.mp hx
      obtain ⟨hy1, hy2⟩ := mem_cylinder_succ.mp hy
      rw [Fin.prod_univ_succ]
      calc |x - y| ≤ c (w 0) * |g (w 0) x - g (w 0) y| := hexp _ x hx1 y hy1
        _ ≤ c (w 0) * ∏ i : Fin n, c (w i.succ) :=
          mul_le_mul_of_nonneg_left (ih (Fin.tail w) _ hx2 _ hy2) (hc0 _)
  obtain ⟨q, hq0, hq1, hcq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ l, c l ≤ q := by
    rcases isEmpty_or_nonempty L with hL | hL
    · exact ⟨0, le_rfl, zero_lt_one, fun l => (IsEmpty.false l).elim⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_max c
      exact ⟨c l₀, hc0 l₀, hc1 l₀, hl₀⟩
  have hprod : ∀ n (w : Fin n → L), ∏ i, c (w i) ≤ q ^ n := by
    intro n w
    calc ∏ i, c (w i) ≤ ∏ _i : Fin n, q :=
          Finset.prod_le_prod₀ (fun i _ => hc0 _) (fun i _ => hcq _)
      _ = q ^ n := by simp
  have hed : ∀ n (w : Fin n → L),
      Metric.ediam (cylinder K E g n w) ≤ ENNReal.ofReal (∏ i, c (w i)) := by
    intro n w
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hdiam n w x hx y hy)
  have hmesh : Tendsto (fun n : ℕ => ENNReal.ofReal (q ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have H := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n : ℕ => Fin n → L) t K _ hmesh
    (cylinder K E g)
    (Eventually.of_forall fun n w => (hed n w).trans (ENNReal.ofReal_le_ofReal (hprod n w)))
    (Eventually.of_forall hcylcov)
  have hsum : ∀ n : ℕ, ∑ w : Fin n → L, Metric.ediam (cylinder K E g n w) ^ t ≤
      ENNReal.ofReal ((∑ l, c l ^ t) ^ n) := by
    intro n
    calc ∑ w : Fin n → L, Metric.ediam (cylinder K E g n w) ^ t
        ≤ ∑ w : Fin n → L, ENNReal.ofReal ((∏ i, c (w i)) ^ t) := by
          gcongr with w
          rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ => hc0 _) ht]
          exact ENNReal.rpow_le_rpow (hed n w) ht
      _ = ENNReal.ofReal (∑ w : Fin n → L, (∏ i, c (w i)) ^ t) :=
          (ENNReal.ofReal_sum_of_nonneg fun w _ =>
            Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hc0 _) _).symm
      _ = ENNReal.ofReal ((∑ l, c l ^ t) ^ n) := by
          rw [Fintype.sum_pow]
          congr 1
          exact Finset.sum_congr rfl fun w _ =>
            (Real.finsetProd_rpow _ _ (fun i _ => hc0 _) t).symm
  have hθ0 : 0 ≤ ∑ l, c l ^ t := Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hc0 l) _
  have hcost : Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ l, c l ^ t) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ)
  refine le_antisymm (H.trans ?_) zero_le
  calc liminf (fun n => ∑ w : Fin n → L, Metric.ediam (cylinder K E g n w) ^ t) atTop
      ≤ liminf (fun n : ℕ => ENNReal.ofReal ((∑ l, c l ^ t) ^ n)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := hcost.liminf_eq

/-- Under strong separation the attractor has positive Hausdorff measure in its dimension. -/
theorem hausdorffMeasure_ne_zero (hα : 0 < α) (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) (hsep : StrongSeparation f K) {s : ℝ} (hs : 0 < s)
    (hdim : dimH K = ENNReal.ofReal s) : Measure.hausdorffMeasure s K ≠ 0 := by
  intro h0
  obtain ⟨η, hη, hsepK⟩ := separation_constant hf hK hsep
  obtain ⟨D, hD, hdist⟩ := distortion_bound hα hf
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have ha : 0 < η / D := div_pos hη hD0
  -- A finite cover with `∑ d_l ^ s < (η / D) ^ s`.
  obtain ⟨T, V, d, hd0, hdV, hcov, hsum⟩ :=
    exists_finite_cover hK.isCompact hs h0 (Real.rpow_pos_of_pos ha s)
  let c : T → ℝ := fun l => d l / (η / D)
  have hc0 : ∀ l, 0 < c l := fun l => div_pos (hd0 l) ha
  have hθs : ∑ l : T, c l ^ s < 1 := by
    have he : ∑ l : T, c l ^ s = (∑ l ∈ T, d l ^ s) / (η / D) ^ s := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun l _ => Real.div_rpow (hd0 l).le ha.le s
    rw [he, div_lt_one (Real.rpow_pos_of_pos ha s)]
    exact hsum
  have hc1 : ∀ l, c l < 1 := by
    intro l
    by_contra hle
    have h1 := Finset.single_le_sum (f := fun l => c l ^ s)
      (fun l _ => (Real.rpow_pos_of_pos (hc0 l) s).le) (Finset.mem_univ l)
    have h2 := Real.one_le_rpow (not_lt.mp hle) hs.le
    linarith
  -- An exponent `t < s` with `∑ c_l ^ t < 1`.
  have hcont : Continuous fun t : ℝ => ∑ l : T, c l ^ t :=
    continuous_finsetSum _ fun l _ =>
      continuous_const.rpow continuous_id fun _ => Or.inl (hc0 l).ne'
  obtain ⟨t, ⟨ht0, hts⟩, hθt⟩ : ∃ t, t ∈ Ioo 0 s ∧ ∑ l : T, c l ^ t < 1 :=
    ((show ∀ᶠ t in 𝓝[<] s, t ∈ Ioo 0 s from Ioo_mem_nhdsLT hs).and
      (((hcont.tendsto s).eventually (eventually_lt_nhds hθs)).filter_mono
        nhdsWithin_le_nhds)).exists
  -- Expanding maps on the pieces `K ∩ V l`.
  have hg : ∀ l : T, ∃ g : ℝ → ℝ, MapsTo g (K ∩ V l) K ∧
      ∀ x ∈ K ∩ V l, ∀ y ∈ K ∩ V l, |x - y| ≤ c l * |g x - g y| := by
    intro l
    obtain ⟨g, hgK, hg⟩ := expanding_map hf hK hη.le hD0 hdist hsepK (E := K ∩ V l)
      inter_subset_left (fun x hx y hy => hdV l x hx.2 y hy.2)
    refine ⟨g, hgK, fun x hx y hy => ?_⟩
    have h := hg x hx y hy
    change |x - y| ≤ d l / (η / D) * |g x - g y|
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact h
  choose g hgK hgexp using hg
  have hμ := hausdorffMeasure_eq_zero_of_expanding hK.subset_I (fun l : T => K ∩ V l)
    (fun x hx => by
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨l, hl⟩, hx, hxl⟩)
    g c (fun l => (hc0 l).le) hc1 hgK hgexp ht0.le hθt
  have hle : dimH K ≤ ENNReal.ofReal t :=
    dimH_le_of_hausdorffMeasure_ne_top (d := t.toNNReal)
      (by rw [Real.coe_toNNReal _ ht0.le, hμ]; exact ENNReal.zero_ne_top)
  rw [hdim, ENNReal.ofReal_le_ofReal_iff ht0.le] at hle
  linarith

end SmoothDimensionDrop.StrongSep
