module

public import SmoothDimensionDrop.BoxDim

@[expose] public section

/-!
# Falconer's implicit theorem

A compact subset of the line that maps into each of its small balls, with expansion
comparable to the radius, has upper box dimension at most its Hausdorff dimension.
See K. J. Falconer, *Dimensions and measures of quasi self-similar sets*, Proc. Amer.
Math. Soc. 106 (1989), 543–554.

## Proof

Let `dimH K < t`. For small `r`, the hypothesis applied at the points of a finite subset
`F ⊆ K` with pairwise distances greater than `3 r` gives self-maps of `K` that expand
distances by `c r` and have pairwise `r`-separated images. For such a family of `m` maps
with expansion `ρ < 1` and `m ρ ^ t ≥ 1`, the images of `K` under distinct words of length
`k` are `ρ ^ k η`-separated, and Kraft's inequality for the words met by the sets of a
finite cover shows `μH[t] K > 0` (`Implicit.hausdorffMeasure_ne_zero`). Hence
`card F < (c r) ^ (-t)`, which bounds the covering number `N_{3r}(K)`.
-/

namespace SmoothDimensionDrop

open Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace Implicit

variable {ι : Type*}

/-- The map of a concatenation is the composition of the maps. -/
theorem wordMap_append_eq_comp (g : ι → ℝ → ℝ) (u v : List ι) :
    wordMap g (u ++ v) = wordMap g u ∘ wordMap g v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    show g i ∘ wordMap g (u ++ v) = (g i ∘ wordMap g u) ∘ wordMap g v
    rw [ih]
    rfl

/-- Word maps of self-maps of `K` are self-maps of `K`. -/
theorem mapsTo_wordMap {g : ι → ℝ → ℝ} {K : Set ℝ} (hg : ∀ i, MapsTo (g i) K K)
    (w : List ι) : MapsTo (wordMap g w) K K := by
  induction w with
  | nil => exact mapsTo_id K
  | cons i w ih => exact (hg i).comp ih

/-- Cylinder separation. If the maps `g i` expand distances on `K` by at least `ρ ≤ 1` and
their images of `K` are pairwise `η`-separated, then the images of `K` under the maps of two
distinct words of length `k` are `ρ ^ k η`-separated. -/
theorem le_abs_wordMap_sub {g : ι → ℝ → ℝ} {K : Set ℝ} {ρ η : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hg : ∀ i, MapsTo (g i) K K)
    (hexp : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ρ * |y - z| ≤ |g i y - g i z|)
    (hsep : ∀ i j, i ≠ j → ∀ y ∈ K, ∀ z ∈ K, η ≤ |g i y - g j z|) :
    ∀ u v : List ι, u.length = v.length → u ≠ v → ∀ y ∈ K, ∀ z ∈ K,
      ρ ^ u.length * η ≤ |wordMap g u y - wordMap g v z| := by
  intro u
  induction u with
  | nil =>
    intro v hl hne
    exact absurd (List.length_eq_zero_iff.mp hl.symm).symm hne
  | cons i u ih =>
    intro v hl hne y hy z hz
    cases v with
    | nil => simp at hl
    | cons j v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hu := mapsTo_wordMap hg u hy
      have hv := mapsTo_wordMap hg v hz
      show _ ≤ |g i (wordMap g u y) - g j (wordMap g v z)|
      by_cases hij : i = j
      · subst hij
        have hne' : u ≠ v := fun h => hne (h ▸ rfl)
        calc ρ ^ (i :: u).length * η = ρ * (ρ ^ u.length * η) := by
              simp only [List.length_cons]; ring
          _ ≤ ρ * |wordMap g u y - wordMap g v z| :=
              mul_le_mul_of_nonneg_left (ih v hl hne' y hy z hz) hρ0
          _ ≤ _ := hexp i _ hu _ hv
      · calc ρ ^ (i :: u).length * η ≤ 1 * η :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1) hη
          _ = η := one_mul η
          _ ≤ _ := hsep i j hij _ hu _ hv

/-- An alphabet `ι` with `card ι * a ≥ 1` is nonempty. -/
theorem nonempty_of_one_le_card_mul [Fintype ι] {a : ℝ} (hma : 1 ≤ Fintype.card ι * a) :
    Nonempty ι := by
  rw [← Fintype.card_pos_iff]
  by_contra h0
  simp only [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0] at hma
  simp at hma
  linarith

/-- Kraft's inequality. Let `a ≥ 0` with `card ι * a ≥ 1`. If every word of length `N` has
a prefix among the words `u l`, `l ∈ T`, all of length at most `N`, then
`∑_{l ∈ T} a ^ |u l| ≥ 1`. -/
theorem one_le_sum_pow_length [Fintype ι] {α : Type*} {a : ℝ} (ha : 0 ≤ a)
    (hma : 1 ≤ Fintype.card ι * a) :
    ∀ (N : ℕ) (T : Finset α) (u : α → List ι), (∀ l ∈ T, (u l).length ≤ N) →
      (∀ w : List ι, w.length = N → ∃ l ∈ T, u l <+: w) →
      1 ≤ ∑ l ∈ T, a ^ (u l).length := by
  classical
  obtain ⟨i₀⟩ := nonempty_of_one_le_card_mul hma
  intro N
  induction N with
  | zero =>
    intro T u hlen hcov
    obtain ⟨l, hl, -⟩ := hcov [] rfl
    have h0 : (u l).length = 0 := Nat.le_zero.mp (hlen l hl)
    calc (1 : ℝ) = a ^ (u l).length := by rw [h0, pow_zero]
      _ ≤ ∑ l ∈ T, a ^ (u l).length :=
          Finset.single_le_sum (f := fun l => a ^ (u l).length) (fun l _ => pow_nonneg ha _) hl
  | succ N ih =>
    intro T u hlen hcov
    by_cases h0 : ∃ l ∈ T, u l = []
    · obtain ⟨l, hl, hnil⟩ := h0
      calc (1 : ℝ) = a ^ (u l).length := by rw [hnil]; simp
        _ ≤ ∑ l ∈ T, a ^ (u l).length :=
            Finset.single_le_sum (f := fun l => a ^ (u l).length) (fun l _ => pow_nonneg ha _) hl
    push Not at h0
    have hcons : ∀ l ∈ T, u l = (u l).headD i₀ :: (u l).tail := by
      intro l hl
      obtain ⟨j, r, hjr⟩ := List.exists_cons_of_ne_nil (h0 l hl)
      rw [hjr]
      rfl
    have key : ∀ i : ι,
        1 ≤ ∑ l ∈ T with (u l).headD i₀ = i, a ^ (u l).tail.length := by
      intro i
      apply ih (T.filter fun l => (u l).headD i₀ = i) (fun l => (u l).tail)
      · intro l hl
        rw [Finset.mem_filter] at hl
        have := hlen l hl.1
        rw [List.length_tail]
        omega
      · intro w hw
        obtain ⟨l, hl, hpre⟩ := hcov (i :: w) (by simp [hw])
        rw [hcons l hl] at hpre
        rw [List.cons_prefix_cons] at hpre
        exact ⟨l, Finset.mem_filter.mpr ⟨hl, hpre.1⟩, hpre.2⟩
    calc (1 : ℝ) ≤ Fintype.card ι * a := hma
      _ = ∑ _i : ι, a := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, a * ∑ l ∈ T with (u l).headD i₀ = i, a ^ (u l).tail.length := by
          gcongr with i
          exact le_mul_of_one_le_right ha (key i)
      _ = ∑ i : ι, ∑ l ∈ T with (u l).headD i₀ = i, a ^ (u l).length := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_filter] at hl
          conv_rhs => rw [hcons l hl.1]
          rw [List.length_cons, pow_succ]
          ring
      _ = ∑ l ∈ T, a ^ (u l).length := Finset.sum_fiberwise T _ _

/-- The finite covering estimate. Let `K` be nonempty and let the maps `g i`, `i ∈ ι`, be
self-maps of `K` that expand distances on `K` by at least `ρ ∈ (0, 1)`, with pairwise
`η`-separated images of `K`, and `card ι * ρ ^ t ≥ 1`. If finitely many sets `V l` of
diameters at most `d l > 0` cover `K`, then `∑ d_l ^ t ≥ (ρ η) ^ t`. -/
theorem le_sum_rpow_of_cover [Fintype ι] {K : Set ℝ} (hK : K.Nonempty) {g : ι → ℝ → ℝ}
    {ρ η t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (ht : 0 ≤ t)
    (hm : 1 ≤ Fintype.card ι * ρ ^ t) (hg : ∀ i, MapsTo (g i) K K)
    (hexp : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ρ * |y - z| ≤ |g i y - g i z|)
    (hsep : ∀ i j, i ≠ j → ∀ y ∈ K, ∀ z ∈ K, η ≤ |g i y - g j z|)
    {α : Type*} (T : Finset α) (V : α → Set ℝ) (d : α → ℝ) (hd : ∀ l ∈ T, 0 < d l)
    (hV : ∀ l ∈ T, ∀ x ∈ V l, ∀ y ∈ V l, |x - y| ≤ d l)
    (hcov : K ⊆ ⋃ l ∈ T, V l) :
    (ρ * η) ^ t ≤ ∑ l ∈ T, d l ^ t := by
  classical
  obtain ⟨i₀⟩ := nonempty_of_one_le_card_mul hm
  -- The scale `k = k l` of the set `V l` satisfies `ρ ^ (k + 1) η ≤ d l`, and
  -- `d l < ρ ^ k η` when `k ≥ 1`.
  obtain ⟨k, hk_mem, hk_lt⟩ : ∃ k : α → ℕ, (∀ l ∈ T, ρ ^ (k l + 1) * η ≤ d l) ∧
      (∀ l ∈ T, 0 < k l → d l < ρ ^ k l * η) := by
    refine ⟨fun l => sInf {k : ℕ | ρ ^ (k + 1) * η ≤ d l}, fun l hl => ?_, fun l hl hpos => ?_⟩
    · have hne : {k : ℕ | ρ ^ (k + 1) * η ≤ d l}.Nonempty := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hd l hl) hη) hρ1
        refine ⟨n, ?_⟩
        show ρ ^ (n + 1) * η ≤ d l
        have h1 : ρ ^ (n + 1) ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ n)
        rw [lt_div_iff₀ hη] at hn
        nlinarith
      exact Nat.sInf_mem hne
    · simp only at hpos ⊢
      have := Nat.notMem_of_lt_sInf (Nat.sub_one_lt hpos.ne')
      simp only [mem_ofPred_eq, not_le] at this
      rwa [Nat.sub_one_add_one hpos.ne'] at this
  -- Each `V l` meets the images of `K` under at most one word of length `k l`.
  have huniq : ∀ l ∈ T, ∀ u v : List ι, u.length = k l → v.length = k l →
      ∀ y ∈ K, ∀ z ∈ K, wordMap g u y ∈ V l → wordMap g v z ∈ V l → u = v := by
    intro l hl u v hu hv y hy z hz hyV hzV
    by_contra hne
    have h1 := le_abs_wordMap_sub hρ0.le hρ1.le hη.le hg hexp hsep u v (hu.trans hv.symm)
      hne y hy z hz
    have h2 := hV l hl _ hyV _ hzV
    rcases Nat.eq_zero_or_pos (k l) with h0 | hpos
    · rw [h0, List.length_eq_zero_iff] at hu hv
      exact hne (hu.trans hv.symm)
    · rw [hu] at h1
      linarith [hk_lt l hl hpos]
  -- The word attached to `V l`.
  obtain ⟨u, hu_len, hu_spec⟩ : ∃ u : α → List ι, (∀ l, (u l).length = k l) ∧
      ∀ l, (∃ w : List ι, w.length = k l ∧ ∃ y ∈ K, wordMap g w y ∈ V l) →
        ∃ y ∈ K, wordMap g (u l) y ∈ V l := by
    have : ∀ l, ∃ w : List ι, w.length = k l ∧
        ((∃ w : List ι, w.length = k l ∧ ∃ y ∈ K, wordMap g w y ∈ V l) →
          ∃ y ∈ K, wordMap g w y ∈ V l) := by
      intro l
      by_cases hP : ∃ w : List ι, w.length = k l ∧ ∃ y ∈ K, wordMap g w y ∈ V l
      · obtain ⟨w, hw, hwV⟩ := hP
        exact ⟨w, hw, fun _ => hwV⟩
      · exact ⟨List.replicate (k l) i₀, by simp, fun h => absurd h hP⟩
    choose u hu_len hu_spec using this
    exact ⟨u, hu_len, hu_spec⟩
  have hkraft := one_le_sum_pow_length (ι := ι) (Real.rpow_nonneg hρ0.le t) hm (T.sup k) T u
    (fun l hl => (hu_len l).symm ▸ Finset.le_sup hl) (by
      intro w hw
      obtain ⟨y, hy⟩ := hK
      have hz : wordMap g w y ∈ K := mapsTo_wordMap hg w hy
      obtain ⟨l, hl, hzV⟩ : ∃ l ∈ T, wordMap g w y ∈ V l := by simpa using hcov hz
      have hkw : k l ≤ w.length := hw ▸ Finset.le_sup hl
      have hp_len : (w.take (k l)).length = k l := by simp [hkw]
      have hsplit : wordMap g w y = wordMap g (w.take (k l)) (wordMap g (w.drop (k l)) y) := by
        conv_lhs => rw [← List.take_append_drop (k l) w]
        rw [wordMap_append_eq_comp]
        rfl
      have hy' := mapsTo_wordMap hg (w.drop (k l)) hy
      rw [hsplit] at hzV
      obtain ⟨y'', hy'', hV''⟩ := hu_spec l ⟨_, hp_len, _, hy', hzV⟩
      have hul : u l = w.take (k l) :=
        huniq l hl _ _ (hu_len l) hp_len y'' hy'' _ hy' hV'' hzV
      exact ⟨l, hl, hul ▸ List.take_prefix _ _⟩)
  calc (ρ * η) ^ t ≤ (ρ * η) ^ t * ∑ l ∈ T, (ρ ^ t) ^ (u l).length :=
        le_mul_of_one_le_right (by positivity) hkraft
    _ = ∑ l ∈ T, (ρ * η) ^ t * (ρ ^ t) ^ (u l).length := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ T, d l ^ t := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [hu_len, Real.rpow_pow_comm hρ0.le, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ ht
      calc ρ * η * ρ ^ k l = ρ ^ (k l + 1) * η := by ring
        _ ≤ d l := hk_mem l hl

/-- Positivity of the Hausdorff measure. Let `K` be nonempty and compact, and let the maps
`g i`, `i ∈ ι`, be self-maps of `K` that expand distances on `K` by at least `ρ ∈ (0, 1)`,
with pairwise `η`-separated images of `K`. If `t > 0` and `card ι * ρ ^ t ≥ 1`, then
`μH[t] K > 0`. -/
theorem hausdorffMeasure_ne_zero [Fintype ι] {K : Set ℝ} (hKc : IsCompact K)
    (hK : K.Nonempty) {g : ι → ℝ → ℝ} {ρ η : ℝ} {t : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (ht : 0 < t) (hm : 1 ≤ Fintype.card ι * ρ ^ (t : ℝ))
    (hg : ∀ i, MapsTo (g i) K K)
    (hexp : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ρ * |y - z| ≤ |g i y - g i z|)
    (hsep : ∀ i j, i ≠ j → ∀ y ∈ K, ∀ z ∈ K, η ≤ |g i y - g j z|) :
    MeasureTheory.Measure.hausdorffMeasure (t : ℝ) K ≠ 0 := by
  intro h0
  have htr : (0 : ℝ) < t := ht
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (ρ * η) ^ (t : ℝ) / (2 ^ (t : ℝ) + 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  -- A cover of `K` by sets of diameter at most `1` with `∑ diam ^ t < κ`.
  rw [MeasureTheory.Measure.hausdorffMeasure_apply] at h0
  have h1 : ⨅ (U : ℕ → Set ℝ) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ 1),
      ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ) < ENNReal.ofReal κ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_pos.mpr hκ0)
    calc _ ≤ ⨆ (r : ℝ≥0∞) (_ : 0 < r),
          ⨅ (U : ℕ → Set ℝ) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ r),
            ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ) :=
          le_iSup₂_of_le (1 : ℝ≥0∞) one_pos le_rfl
      _ = 0 := h0
  obtain ⟨U, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨hUcov, h3⟩ := iInf_lt_iff.mp h2
  obtain ⟨hUdiam, hUsum⟩ := iInf_lt_iff.mp h3
  -- Small positive errors `ε' n` with `∑ ε' n < κ`.
  obtain ⟨ε', hε'0, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hκ0).ne' ℕ
  -- Open neighbourhoods `V n` of the sets `U n`, of diameter at most `d n > 0`.
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun n => (Metric.ediam (U n)).toReal := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun n => max (2 * D n) ((ε' n : ℝ) ^ (t : ℝ)⁻¹) :=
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
  have hcovV : K ⊆ ⋃ n, Metric.thickening (d n / 4) (U n) := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hUcov hx)
    exact mem_iUnion.mpr ⟨n, Metric.self_subset_thickening (by linarith [hd0 n]) _ hn⟩
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover _ (fun n => Metric.isOpen_thickening) hcovV
  have hcore := le_sum_rpow_of_cover hK hρ0 hρ1 hη htr.le hm hg hexp hsep T _ d
    (fun l _ => hd0 l) (fun l _ => hV l) hT
  -- Comparison of `d n ^ t` with the terms of the sums.
  have hpt : ∀ n, ENNReal.ofReal (d n ^ (t : ℝ)) ≤
      ENNReal.ofReal (2 ^ (t : ℝ)) * (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ)) +
        ε' n := by
    intro n
    have hDt : ENNReal.ofReal (D n ^ (t : ℝ)) ≤
        ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ) := by
      rcases (U n).eq_empty_or_nonempty with he | hne
      · simp [hD, he, Real.zero_rpow htr.ne']
      · rw [iSup_pos hne, hD]
        dsimp only
        rw [ENNReal.toReal_rpow]
        exact ENNReal.ofReal_toReal_le
    have hreal : d n ^ (t : ℝ) ≤ 2 ^ (t : ℝ) * D n ^ (t : ℝ) + ε' n := by
      have he : ((ε' n : ℝ) ^ (t : ℝ)⁻¹) ^ (t : ℝ) = ε' n :=
        Real.rpow_inv_rpow (NNReal.coe_nonneg _) htr.ne'
      have hε0 : (0 : ℝ) ≤ ε' n := NNReal.coe_nonneg _
      have h2D : 0 ≤ 2 ^ (t : ℝ) * D n ^ (t : ℝ) := by have := hD0 n; positivity
      rcases le_total (2 * D n) ((ε' n : ℝ) ^ (t : ℝ)⁻¹) with hle | hle
      · rw [hd]
        simp only
        rw [max_eq_right hle, he]
        linarith
      · rw [hd]
        simp only
        rw [max_eq_left hle, Real.mul_rpow (by norm_num) (hD0 n)]
        linarith
    calc ENNReal.ofReal (d n ^ (t : ℝ))
        ≤ ENNReal.ofReal (2 ^ (t : ℝ) * D n ^ (t : ℝ) + ε' n) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 ^ (t : ℝ)) * ENNReal.ofReal (D n ^ (t : ℝ)) + ε' n := by
          have := hD0 n
          rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by gcongr
  have hsum : ENNReal.ofReal (∑ l ∈ T, d l ^ (t : ℝ)) ≤
      ENNReal.ofReal (2 ^ (t : ℝ)) * ENNReal.ofReal κ + ENNReal.ofReal κ :=
    calc ENNReal.ofReal (∑ l ∈ T, d l ^ (t : ℝ))
        = ∑ l ∈ T, ENNReal.ofReal (d l ^ (t : ℝ)) :=
          ENNReal.ofReal_sum_of_nonneg fun l _ => by have := hd0 l; positivity
      _ ≤ ∑' n, ENNReal.ofReal (d n ^ (t : ℝ)) := ENNReal.sum_le_tsum T
      _ ≤ ∑' n, (ENNReal.ofReal (2 ^ (t : ℝ)) *
            (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ)) + ε' n) :=
          ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal (2 ^ (t : ℝ)) *
            ∑' n, (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ (t : ℝ)) +
            ∑' n, (ε' n : ℝ≥0∞) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 ^ (t : ℝ)) * ENNReal.ofReal κ + ENNReal.ofReal κ := by
          exact add_le_add (mul_le_mul_right hUsum.le _) hε'sum.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hκ0.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have hP : 0 < (ρ * η) ^ (t : ℝ) := by positivity
  have hlt : 2 ^ (t : ℝ) * κ + κ < (ρ * η) ^ (t : ℝ) := by
    have h2 : (0 : ℝ) < 2 ^ (t : ℝ) := by positivity
    rw [show 2 ^ (t : ℝ) * κ + κ =
        (ρ * η) ^ (t : ℝ) * ((2 ^ (t : ℝ) + 1) / (2 ^ (t : ℝ) + 2)) by rw [hκ]; ring]
    exact mul_lt_of_lt_one_right hP ((div_lt_one (by positivity)).mpr (by linarith))
  linarith

/-- If every finite `ε`-separated subset of `A` has at most `n` points, then `A` is covered
by `n` closed balls of radius `ε`. -/
theorem externalCoveringNumber_le_of_forall_card_le {A : Set ℝ} {ε : ℝ≥0} {n : ℕ}
    (h : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ A → Metric.IsSeparated (ε : ℝ≥0∞) (F : Set ℝ) →
      F.card ≤ n) :
    Metric.externalCoveringNumber ε A ≤ n := by
  refine (Metric.externalCoveringNumber_le_coveringNumber ε A).trans
    ((Metric.coveringNumber_le_packingNumber ε A).trans ?_)
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hCA hCsep
  by_contra hlt
  push Not at hlt
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ C.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨C', hC'C, hC'card⟩ := Set.exists_subset_encard_eq hle
  have hfin : C'.Finite := Set.finite_of_encard_eq_coe hC'card
  have hcard := h hfin.toFinset (by simpa using hC'C.trans hCA)
    (by simpa using hCsep.subset hC'C)
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_inj] at hC'card
  omega

/-- The packing bound. Let `K` satisfy the hypothesis of the implicit theorem, let
`dimH K < t` with `t > 0`, and let `0 < r < r₀` with `c r < 1`. Then every finite subset of
`K` with pairwise distances greater than `3 r` has fewer than `(c r) ^ (-t)` points. -/
theorem card_mul_rpow_lt_one {K : Set ℝ} (hK : IsCompact K) {c r₀ : ℝ}
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z|)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : dimH K < t) {r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hc : 0 < c) (hcr : c * r < 1) (F : Finset ℝ) (hF : (F : Set ℝ) ⊆ K)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * r < |x - y|) :
    (F.card : ℝ) * (c * r) ^ (t : ℝ) < 1 := by
  by_contra hge
  push Not at hge
  choose g hgK hgexp using fun x : F => h x (hF x.2) r hr hrr₀
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hge
    linarith
  obtain ⟨x₀, hx₀⟩ := hFne
  have hμ := hausdorffMeasure_ne_zero (ι := F) hK ⟨x₀, hF hx₀⟩ (g := g) (ρ := c * r) (η := r)
    (by positivity) hcr hr ht0 (by rw [Fintype.card_coe]; exact hge)
    (fun x _ hy => (hgK x hy).1) (fun x y hy z hz => hgexp x y hy z hz) (by
      intro x x' hxx' y hy z hz
      have ha := (hgK x hy).2
      have hb := (hgK x' hz).2
      rw [Metric.mem_closedBall, Real.dist_eq] at ha hb
      have hne : (x : ℝ) ≠ x' := fun h => hxx' (Subtype.ext h)
      have h3 := hsep x x.2 x' x'.2 hne
      have t1 := abs_sub_le (x : ℝ) (g x y) x'
      have t2 := abs_sub_le (g x y) (g x' z) x'
      rw [abs_sub_comm (x : ℝ) (g x y)] at t1
      linarith)
  exact absurd (le_dimH_of_hausdorffMeasure_ne_zero hμ) (not_le.mpr ht)

end Implicit

/-- Falconer's implicit theorem on the line. -/
theorem upperBoxDim_le_dimH_of_implicit {K : Set ℝ} (hK : IsCompact K) {c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (h : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ g : ℝ → ℝ, MapsTo g K (K ∩ Metric.closedBall x r) ∧
        ∀ y ∈ K, ∀ z ∈ K, c * r * |y - z| ≤ |g y - g z|) :
    upperBoxDim K ≤ dimH K := by
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  obtain ⟨t, htK, htq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  obtain ⟨s, hts, hsq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htq
  have ht0 : 0 < t := ENNReal.coe_pos.mp (zero_le.trans_lt htK)
  have hts' : (t : ℝ) < s := by exact_mod_cast ENNReal.coe_lt_coe.mp hts
  refine le_trans ?_ hsq.le
  refine iInf₂_le s ?_
  show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    (Metric.externalCoveringNumber r.toNNReal K : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-(s : ℝ)))
  have hev1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < min (3 * r₀) (3 / c) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (c / 3) ^ (-(t : ℝ)) ≤ r ^ ((t : ℝ) - s) :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3] with r hr0 hr1 hr2
  have hr'0 : 0 < r / 3 := by positivity
  have hr'r₀ : r / 3 < r₀ := by
    have := lt_of_lt_of_le hr1 (min_le_left _ _)
    linarith
  have hcr' : c * (r / 3) < 1 := by
    have := lt_of_lt_of_le hr1 (min_le_right _ _)
    rw [lt_div_iff₀ hc] at this
    linarith
  have hbound : (c * (r / 3)) ^ (-(t : ℝ)) ≤ r ^ (-(s : ℝ)) := by
    rw [show c * (r / 3) = c / 3 * r by ring, Real.mul_rpow (by positivity) hr0.le]
    calc (c / 3) ^ (-(t : ℝ)) * r ^ (-(t : ℝ)) ≤ r ^ ((t : ℝ) - s) * r ^ (-(t : ℝ)) := by
          gcongr
      _ = r ^ (-(s : ℝ)) := by rw [← Real.rpow_add hr0]; ring_nf
  have hcov := Implicit.externalCoveringNumber_le_of_forall_card_le (A := K)
    (ε := r.toNNReal) (n := ⌊r ^ (-(s : ℝ))⌋₊) (by
      intro F hFK hFsep
      apply Nat.le_floor
      have hsep' : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3 * (r / 3) < |x - y| := by
        intro x hx y hy hxy
        have h1 : ENNReal.ofReal r < ENNReal.ofReal (dist x y) := by
          rw [← edist_dist]
          exact hFsep hx hy hxy
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le, Real.dist_eq] at h1
        linarith
      have hlt := Implicit.card_mul_rpow_lt_one hK h ht0 htK hr'0 hr'r₀ hc hcr' F hFK hsep'
      have hpos : 0 < (c * (r / 3)) ^ (t : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity)] at hbound
      calc (F.card : ℝ) ≤ 1 / (c * (r / 3)) ^ (t : ℝ) := (le_div_iff₀ hpos).mpr hlt.le
        _ = ((c * (r / 3)) ^ (t : ℝ))⁻¹ := one_div _
        _ ≤ r ^ (-(s : ℝ)) := hbound)
  calc (Metric.externalCoveringNumber r.toNNReal K : ℝ≥0∞)
      ≤ ((⌊r ^ (-(s : ℝ))⌋₊ : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hcov
    _ = (⌊r ^ (-(s : ℝ))⌋₊ : ℝ≥0∞) := ENat.toENNReal_coe _
    _ ≤ ENNReal.ofReal (r ^ (-(s : ℝ))) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

end SmoothDimensionDrop
