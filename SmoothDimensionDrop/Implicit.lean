module

public import SmoothDimensionDrop.Words
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
# Positivity of the Hausdorff measure for expanding maps with separated images

The core of Falconer's implicit theorem (K. J. Falconer, *Dimensions and measures of quasi
self-similar sets*, Proc. Amer. Math. Soc. 106 (1989), 543–554). For a family of `m` self-maps
of a compact set `K ⊆ ℝ` with expansion `ρ < 1`, pairwise `η`-separated images of `K` and
`m ρ ^ t ≥ 1`, the images of `K` under distinct words of length `k` are `ρ ^ k η`-separated,
and Kraft's inequality for the words met by the sets of a finite cover shows `μH[t] K > 0`
(`Implicit.hausdorffMeasure_ne_zero`).
-/

namespace SmoothDimensionDrop

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Implicit

variable {ι : Type*}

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
  | nil => exact fun v hl hne => absurd (List.length_eq_zero_iff.mp hl.symm).symm hne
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
        rw [List.length_cons, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih v hl (fun h => hne (h ▸ rfl)) y hy z hz) hρ0).trans
          (hexp i _ hu _ hv)
      · exact (mul_le_of_le_one_left hη (pow_le_one₀ hρ0 hρ1)).trans (hsep i j hij _ hu _ hv)

/-- Kraft's inequality. Let `a ≥ 0` with `card ι * a ≥ 1`. If every word of length `N` has
a prefix among the words `u l`, `l ∈ T`, all of length at most `N`, then
`∑_{l ∈ T} a ^ |u l| ≥ 1`. -/
theorem one_le_sum_pow_length [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 ≤ a)
    (hma : 1 ≤ Fintype.card ι * a) :
    ∀ (N : ℕ) (T : Finset ℕ) (u : ℕ → List ι), (∀ l ∈ T, (u l).length ≤ N) →
      (∀ w : List ι, w.length = N → ∃ l ∈ T, u l <+: w) →
      1 ≤ ∑ l ∈ T, a ^ (u l).length := by
  classical
  inhabit ι
  have hone {T : Finset ℕ} {u : ℕ → List ι} {l : ℕ} (hl : l ∈ T) (h : u l = []) :
      1 ≤ ∑ l ∈ T, a ^ (u l).length := by
    simpa [h] using Finset.single_le_sum (f := fun l => a ^ (u l).length)
      (fun l _ => pow_nonneg ha _) hl
  intro N
  induction N with
  | zero =>
    intro T u hlen hcov
    obtain ⟨l, hl, hp⟩ := hcov [] rfl
    exact hone hl (List.prefix_nil.1 hp)
  | succ N ih =>
    intro T u hlen hcov
    by_cases h0 : ∃ l ∈ T, u l = []
    · obtain ⟨l, hl, hnil⟩ := h0
      exact hone hl hnil
    push Not at h0
    have hcons (l : ℕ) (hl : l ∈ T) : u l = (u l).head! :: (u l).tail :=
      (List.cons_head!_tail (h0 l hl)).symm
    have key (i : ι) : 1 ≤ ∑ l ∈ T with (u l).head! = i, a ^ (u l).tail.length := by
      refine ih _ (fun l => (u l).tail) (fun l hl => ?_) fun w hw => ?_
      · have := hlen l (Finset.mem_filter.1 hl).1
        rw [List.length_tail]
        omega
      · obtain ⟨l, hl, hpre⟩ := hcov (i :: w) (by simp [hw])
        rw [hcons l hl, List.cons_prefix_cons] at hpre
        exact ⟨l, Finset.mem_filter.mpr ⟨hl, hpre.1⟩, hpre.2⟩
    calc (1 : ℝ) ≤ Fintype.card ι * a := hma
      _ = ∑ _i : ι, a := by simp
      _ ≤ ∑ i : ι, a * ∑ l ∈ T with (u l).head! = i, a ^ (u l).tail.length := by
          gcongr with i
          exact le_mul_of_one_le_right ha (key i)
      _ = ∑ i : ι, ∑ l ∈ T with (u l).head! = i, a ^ (u l).length := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          conv_rhs => rw [hcons l (Finset.mem_filter.1 hl).1]
          rw [List.length_cons, pow_succ']
      _ = ∑ l ∈ T, a ^ (u l).length := Finset.sum_fiberwise T _ _

/-- Finite covers of small cost. If a compact set `E` has `μH[s] E = 0` with `s > 0`, then
for every `κ > 0` it is covered by finitely many sets `V l` of diameters at most `d l > 0`
with `∑ d_l ^ s < κ`. The sets `V l` are open enlargements of the sets of a countable cover
of small cost. -/
theorem exists_finite_cover {E : Set ℝ} (hEc : IsCompact E) {s : ℝ} (hs : 0 < s)
    (h0 : μH[s] E = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (T : Finset ℕ) (V : ℕ → Set ℝ) (d : ℕ → ℝ), (∀ l, 0 < d l) ∧
      (∀ l, ∀ x ∈ V l, ∀ y ∈ V l, |x - y| ≤ d l) ∧ E ⊆ (⋃ l ∈ T, V l) ∧
      ∑ l ∈ T, d l ^ s < κ := by
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = κ / (2 ^ s + 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ' := by rw [hκ']; positivity
  -- A countable cover of `E` by sets of diameter at most `1` with `∑ diam ^ s < κ'`.
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 : ⨅ (U : ℕ → Set ℝ) (_ : E ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ 1),
      ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s < ENNReal.ofReal κ' :=
    (le_iSup₂_of_le (1 : ℝ≥0∞) one_pos le_rfl).trans_lt (h0 ▸ ENNReal.ofReal_pos.mpr hκ0)
  obtain ⟨U, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨hUcov, h3⟩ := iInf_lt_iff.mp h2
  obtain ⟨hUdiam, hUsum⟩ := iInf_lt_iff.mp h3
  -- Small positive errors `ε' n` with `∑ ε' n < κ'`.
  obtain ⟨ε', hε'0, hε'sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.mpr hκ0).ne' ℕ
  -- Open neighbourhoods of the sets `U n`, of diameter at most `d n > 0`.
  set D : ℕ → ℝ := fun n => Metric.diam (U n)
  set d : ℕ → ℝ := fun n => (2 ^ s * D n ^ s + ε' n) ^ s⁻¹
  have hD0 (n : ℕ) : 0 ≤ D n := Metric.diam_nonneg
  have hd0 (n : ℕ) : 0 < d n := by
    have := hD0 n
    have := NNReal.coe_pos.mpr (hε'0 n)
    positivity
  have hds (n : ℕ) : d n ^ s = 2 ^ s * D n ^ s + ε' n :=
    Real.rpow_inv_rpow (by have := hD0 n; positivity) hs.ne'
  have h2D (n : ℕ) : 2 * D n ≤ d n := by
    rw [← Real.rpow_le_rpow_iff (by linarith [hD0 n]) (hd0 n).le hs, hds,
      Real.mul_rpow (by norm_num) (hD0 n)]
    linarith [NNReal.coe_nonneg (ε' n)]
  have hV (n : ℕ) : ∀ x ∈ Metric.thickening (d n / 4) (U n),
      ∀ y ∈ Metric.thickening (d n / 4) (U n), |x - y| ≤ d n := fun x hx y hy => by
    have hb := Metric.isBounded_iff_ediam_ne_top.2 ((hUdiam n).trans_lt ENNReal.one_lt_top).ne
    have := (Metric.dist_le_diam_of_mem hb.thickening hx hy).trans
      (Metric.diam_thickening_le _ (by linarith [hd0 n]))
    rw [← Real.dist_eq]
    linarith [h2D n]
  have hcovV : E ⊆ ⋃ n, Metric.thickening (d n / 4) (U n) := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hUcov hx)
    exact mem_iUnion.mpr ⟨n, Metric.self_subset_thickening (by linarith [hd0 n]) _ hn⟩
  obtain ⟨T, hT⟩ := hEc.elim_finite_subcover _ (fun n => Metric.isOpen_thickening) hcovV
  refine ⟨T, fun n => Metric.thickening (d n / 4) (U n), d, hd0, hV, hT, ?_⟩
  -- Comparison of `d n ^ s` with the terms of the countable sum.
  have hpt (n : ℕ) : ENNReal.ofReal (d n ^ s) ≤
      ENNReal.ofReal (2 ^ s) * (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s) + ε' n := by
    have hDt : ENNReal.ofReal (D n ^ s) ≤ ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s := by
      rcases (U n).eq_empty_or_nonempty with he | hne
      · simp [D, he, Real.zero_rpow hs.ne']
      · rw [iSup_pos hne, show D n = (Metric.ediam (U n)).toReal from rfl, ENNReal.toReal_rpow]
        exact ENNReal.ofReal_toReal_le
    have := hD0 n
    calc ENNReal.ofReal (d n ^ s)
        = ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (D n ^ s) + ε' n := by
          rw [hds, ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg _),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by gcongr
  have hsum : ENNReal.ofReal (∑ l ∈ T, d l ^ s) ≤
      ENNReal.ofReal (2 ^ s) * ENNReal.ofReal κ' + ENNReal.ofReal κ' :=
    calc ENNReal.ofReal (∑ l ∈ T, d l ^ s)
        = ∑ l ∈ T, ENNReal.ofReal (d l ^ s) :=
          ENNReal.ofReal_sum_of_nonneg fun l _ => (Real.rpow_pos_of_pos (hd0 l) s).le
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
    rw [hκ']; field_simp; nlinarith [Real.rpow_pos_of_pos two_pos s]
  linarith

/-- Positivity of the Hausdorff measure. Let `K` be nonempty and compact, and let the maps
`g i`, `i ∈ ι`, be self-maps of `K` that expand distances on `K` by at least `ρ ∈ (0, 1)`,
with pairwise `η`-separated images of `K`. If `t > 0` and `card ι * ρ ^ t ≥ 1`, then
`μH[t] K > 0`: every finite cover of `K` by sets `V l` of diameters at most `d l > 0` has
`∑ d_l ^ t ≥ (ρ η) ^ t`. -/
theorem hausdorffMeasure_ne_zero [Fintype ι] {K : Set ℝ} (hKc : IsCompact K)
    (hK : K.Nonempty) {g : ι → ℝ → ℝ} {ρ η : ℝ} {t : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (ht : 0 < t) (hm : 1 ≤ Fintype.card ι * ρ ^ (t : ℝ))
    (hg : ∀ i, MapsTo (g i) K K)
    (hexp : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ρ * |y - z| ≤ |g i y - g i z|)
    (hsep : ∀ i j, i ≠ j → ∀ y ∈ K, ∀ z ∈ K, η ≤ |g i y - g j z|) :
    μH[(t : ℝ)] K ≠ 0 := by
  classical
  intro h0
  have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => by norm_num [h] at hm)
  obtain ⟨T, V, d, hd, hV, hcov, hsum⟩ := exists_finite_cover hKc (NNReal.coe_pos.2 ht) h0
    (by positivity : 0 < (ρ * η) ^ (t : ℝ))
  set s : ℝ := (t : ℝ)
  -- The scale `k l` of the set `V l` satisfies `ρ ^ (k l + 1) η ≤ d l`, and
  -- `d l < ρ ^ k l η` when `k l ≥ 1`.
  have hex (l : ℕ) : ∃ k : ℕ, ρ ^ (k + 1) * η ≤ d l := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (hd l) hη) hρ1
    rw [lt_div_iff₀ hη] at hn
    exact ⟨n, (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1.le n.le_succ)
      hη.le).trans hn.le⟩
  let k (l : ℕ) := Nat.find (hex l)
  have hk_lt {l : ℕ} (hpos : 0 < k l) : d l < ρ ^ k l * η := by
    have := Nat.find_min (hex l) (Nat.sub_one_lt hpos.ne')
    rwa [not_le, Nat.sub_one_add_one hpos.ne'] at this
  -- Each `V l` meets the images of `K` under at most one word of length `k l`.
  have huniq (l : ℕ) (u v : List ι) (hu : u.length = k l) (hv : v.length = k l) {y z : ℝ}
      (hy : y ∈ K) (hz : z ∈ K) (hyV : wordMap g u y ∈ V l) (hzV : wordMap g v z ∈ V l) :
      u = v := by
    by_contra hne
    have h1 := le_abs_wordMap_sub hρ0.le hρ1.le hη.le hg hexp hsep u v (hu.trans hv.symm)
      hne y hy z hz
    have h2 := hV l _ hyV _ hzV
    rcases Nat.eq_zero_or_pos (k l) with h0 | hpos
    · rw [h0, List.length_eq_zero_iff] at hu hv
      exact hne (hu.trans hv.symm)
    · rw [hu] at h1
      linarith [hk_lt hpos]
  -- The word attached to `V l`.
  have hword (l : ℕ) : ∃ u : List ι, u.length = k l ∧
      ((∃ w : List ι, w.length = k l ∧ ∃ y ∈ K, wordMap g w y ∈ V l) →
        ∃ y ∈ K, wordMap g u y ∈ V l) := by
    by_cases hP : ∃ w : List ι, w.length = k l ∧ ∃ y ∈ K, wordMap g w y ∈ V l
    · exact hP.imp fun w hw => ⟨hw.1, fun _ => hw.2⟩
    · exact ⟨List.replicate (k l) (Classical.arbitrary ι), by simp, fun h => absurd h hP⟩
  choose u hu_len hu_spec using hword
  have hkraft := one_le_sum_pow_length (Real.rpow_nonneg hρ0.le s) hm (T.sup k) T u
    (fun l hl => (hu_len l).symm ▸ Finset.le_sup hl) fun w hw => by
      obtain ⟨y, hy⟩ := hK
      obtain ⟨l, hl, hzV⟩ : ∃ l ∈ T, wordMap g w y ∈ V l := by
        simpa using hcov (mapsTo_wordMap hg w hy)
      have hp_len : (w.take (k l)).length = k l := by simp [hw ▸ Finset.le_sup hl]
      have hy' := mapsTo_wordMap hg (w.drop (k l)) hy
      rw [← List.take_append_drop (k l) w, wordMap_append] at hzV
      obtain ⟨y'', hy'', hV''⟩ := hu_spec l ⟨_, hp_len, _, hy', hzV⟩
      exact ⟨l, hl, huniq l _ _ (hu_len l) hp_len hy'' hy' hV'' hzV ▸ List.take_prefix _ _⟩
  refine hsum.not_ge ?_
  calc (ρ * η) ^ s ≤ (ρ * η) ^ s * ∑ l ∈ T, (ρ ^ s) ^ (u l).length :=
        le_mul_of_one_le_right (by positivity) hkraft
    _ = ∑ l ∈ T, (ρ * η) ^ s * (ρ ^ s) ^ (u l).length := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ T, d l ^ s := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hu_len, Real.rpow_pow_comm hρ0.le, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ t.2
      calc ρ * η * ρ ^ k l = ρ ^ (k l + 1) * η := by ring
        _ ≤ d l := Nat.find_spec (hex l)

end Implicit

end SmoothDimensionDrop
