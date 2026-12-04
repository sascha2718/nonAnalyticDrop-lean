module

public import SmoothDimensionDrop.PressureFunction

@[expose] public section

/-! Lemma 2.1: adjoining sufficiently many copies of one long word map moves the zero of
the pressure into a prescribed interval, stably under small `C¹` perturbations of the copies. -/

namespace SmoothDimensionDrop.RepeatedWordPressure

open Filter Topology
open IntervalGeometry PressureFunction

/-- Lemma 2.1. Suppose that `P(t₀) < 0` and let `ε > 0`. There are a nonempty word `v`, an
integer `m ≥ 1` and `δ > 0` such that for all `C¹` contractions `g_1, …, g_m` of `I` within `δ`
of `f_v` in `C¹`, the system extended by these maps has `P(t₀) > 0` and `P(t₀ + ε) < 0`. -/
theorem repeated_word_pressure {ι : Type*} [Fintype ι] [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {f : ι → ℝ → ℝ} (hf : ∀ i, RegularBranch α (f i)) {t₀ p₀ ε : ℝ} (ht₀ : 0 < t₀)
    (hp : IntervalPressure f t₀ p₀) (hp₀ : p₀ < 0) (hε : 0 < ε) :
    ∃ (v : List ι) (m : ℕ) (δ : ℝ), v ≠ [] ∧ 0 < m ∧ 0 < δ ∧
      ∀ g : Fin m → ℝ → ℝ, (∀ j, C1Contraction (g j)) →
        (∀ j, ∀ x ∈ I, |g j x - wordMap f v x| ≤ δ ∧
          |derivWithin (g j) I x - derivWithin (wordMap f v) I x| ≤ δ) →
        ∃ p q : ℝ, 0 < p ∧ q < 0 ∧ IntervalPressure (Sum.elim f g) t₀ p ∧
          IntervalPressure (Sum.elim f g) (t₀ + ε) q := by
  classical
  have hfB : ∀ i, C1Branch (f i) := fun i => (hf i).c1Branch
  have hs0 : 0 ≤ t₀ + ε := by positivity
  -- A level `k` with `Z_k(t₀ + ε) < 1`.
  obtain ⟨p₁, hp₁⟩ := exists_pressure hfB hs0
  obtain ⟨k, hk⟩ := (hp₁.eventually (gt_mem_nhds
    ((pressure_strictAnti hfB (by linarith) hp hp₁).trans hp₀))).exists
  replace hk : partition f (t₀ + ε) k < 1 :=
    lt_of_not_ge fun h => hk.not_ge (div_nonneg (Real.log_nonneg h) k.cast_nonneg)
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  -- The word `v`: a power of one letter with small Lipschitz constant.
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hL : Tendsto (fun n => intervalLip (wordMap f (List.replicate n i))) atTop (𝓝 0) :=
    squeeze_zero (fun n => (intervalLip_pos hfB _).le)
      (fun n => by simpa using intervalLip_le_prod hfB (fun k => le_rfl) (List.replicate n i))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (intervalLip_nonneg _) (hfB i).1.2.2)
  have hc : Continuous fun r : ℝ => ((Fintype.card ι : ℝ) +
      (2 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε + (2 * r) ^ (t₀ + ε))) ^ k :=
    (continuous_const.add ((continuous_const.mul (Real.continuous_rpow_const hε.le)).add
      ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hs0))).pow k
  obtain ⟨n, hn, hn0⟩ := ((((hc.tendsto 0).comp hL).eventually (gt_mem_nhds
    (by simp [Real.zero_rpow hε.ne', Real.zero_rpow (by positivity : t₀ + ε ≠ 0), hk] :
      _ < (Fintype.card ι : ℝ) ^ k + (1 - partition f (t₀ + ε) k)))).and
    (eventually_ne_atTop 0)).exists
  dsimp only [Function.comp_apply] at hn
  set v := List.replicate n i
  set r := intervalLip (wordMap f v)
  have hr : 0 < r := intervalLip_pos hfB v
  -- The number `m` of copies and the numerical estimates for `δ = r / (2D)`.
  set m := ⌈2 / (r / (2 * D)) ^ t₀⌉₊
  have hlow : 1 < (m : ℝ) * (r / (2 * D)) ^ t₀ := by
    linarith [(div_le_iff₀ (by positivity)).1 (Nat.le_ceil _ : 2 / (r / (2 * D)) ^ t₀ ≤ m)]
  have hup : (m : ℝ) * (r + r / (2 * D)) ^ (t₀ + ε) ≤
      2 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε + (2 * r) ^ (t₀ + ε) := by
    have he : 2 / (r / (2 * D)) ^ t₀ * (2 * r) ^ (t₀ + ε) =
        2 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε := by
      rw [Real.div_rpow hr.le (by positivity), Real.mul_rpow (by norm_num) hr.le,
        Real.rpow_add hr]
      field_simp
    calc (m : ℝ) * (r + r / (2 * D)) ^ (t₀ + ε)
        ≤ (2 / (r / (2 * D)) ^ t₀ + 1) * (2 * r) ^ (t₀ + ε) := by
          gcongr
          · exact (Nat.ceil_lt_add_one (by positivity)).le
          · linarith [div_le_self hr.le (by linarith : (1 : ℝ) ≤ 2 * D)]
      _ = _ := by rw [add_mul, he, one_mul]
  refine ⟨v, m, r / (2 * D), by simpa [v] using hn0,
    Nat.pos_of_ne_zero fun h0 => by norm_num [h0] at hlow, by positivity, fun g hg hgv => ?_⟩
  -- Derivative bounds for the new maps.
  have hglow : ∀ j, ∀ x ∈ I, r / (2 * D) ≤ |derivWithin (g j) I x| := by
    intro j x hx
    have h1 : r / D ≤ |derivWithin (wordMap f v) I x| := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact intervalLip_le_of_deriv (word_contDiffOn hf v) fun z hz => hdist v z hz x hx
    have h2 := abs_sub_abs_le_abs_sub (derivWithin (wordMap f v) I x) (derivWithin (g j) I x)
    rw [abs_sub_comm] at h2
    linarith [(hgv j x hx).2, (by ring : r / D = 2 * (r / (2 * D)))]
  have hgup : ∀ j, intervalLip (g j) ≤ r + r / (2 * D) := fun j =>
    intervalLip_le_of_deriv (hg j).2.1 fun x hx => by
      linarith [derivative_le_lip (word_contDiffOn hf v) hx, (hgv j x hx).2,
        abs_sub_abs_le_abs_sub (derivWithin (g j) I x) (derivWithin (wordMap f v) I x)]
  have hF : ∀ a, C1Branch (Sum.elim f g a) :=
    Sum.rec hfB fun j => ⟨hg j, _, by positivity, hglow j⟩
  -- Positive pressure at `t₀`: the words over the new letters give
  -- `Z_n(t₀) ≥ (m δ ^ t₀) ^ n`.
  obtain ⟨p, hpP⟩ := exists_pressure hF ht₀.le
  have hp : 0 < p := by
    refine (Real.log_pos hlow).trans_le (ge_of_tendsto hpP ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀' (by positivity), ← Real.log_pow]
    refine Real.log_le_log (pow_pos (zero_lt_one.trans hlow) n) ?_
    calc ((m : ℝ) * (r / (2 * D)) ^ t₀) ^ n = ∑ _w : Fin n → Fin m, ((r / (2 * D)) ^ t₀) ^ n := by
          simp [mul_pow]
      _ ≤ partition (Sum.elim f g) t₀ n := Finset.sum_le_sum_of_injOn (fun w => Sum.inr ∘ w)
          Sum.inr_injective.comp_left.injOn (Finset.subset_univ _) (fun w _ => ?_)
          fun v _ _ => Real.rpow_nonneg (intervalLip_nonneg _) t₀
    rw [Real.rpow_pow_comm (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ ht₀.le
    simpa using pow_le_intervalLip_wordMap hF (by positivity) (w := List.ofFn (Sum.inr ∘ w))
      fun i hi => by
        obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hi
        exact hglow (w k)
  -- Negative pressure at `t₀ + ε`. In the level `k` partition sum of the extended system the
  -- words over the old letters contribute `Z_k(t₀ + ε)`, and all other words together at most
  -- `(N + m (r + δ) ^ (t₀ + ε)) ^ k - N ^ k`, since `‖F_w'‖ ≤ ∏ c (w_i)` where `c` is `1` on
  -- the old letters and `r + δ` on the new ones.
  let c : ι ⊕ Fin m → ℝ := Sum.elim 1 fun _ => r + r / (2 * D)
  have hc : ∀ a, intervalLip (Sum.elim f g a) ≤ c a :=
    Sum.rec (fun i => (hfB i).1.2.2.le) hgup
  have key := Finset.sum_le_sum_of_injOn (fun u : Fin k → ι => Sum.inl ∘ u)
    Sum.inl_injective.comp_left.injOn (Finset.subset_univ _) (s := Finset.univ)
    (f := fun u => 1 - intervalLip (wordMap f (List.ofFn u)) ^ (t₀ + ε))
    (g := fun w => ∏ i, c (w i) ^ (t₀ + ε) -
      intervalLip (wordMap (Sum.elim f g) (List.ofFn w)) ^ (t₀ + ε))
    (fun u _ => le_of_eq (by simp [c, ← List.map_ofFn, wordMap_map_inl])) fun w _ _ => by
      rw [sub_nonneg, Real.finsetProd_rpow _ _ fun i _ => (intervalLip_nonneg _).trans (hc _)]
      refine Real.rpow_le_rpow (intervalLip_nonneg _) ?_ hs0
      simpa [List.map_ofFn, List.prod_ofFn] using intervalLip_le_prod hF hc (List.ofFn w)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Fintype.sum_pow (f := fun a => c a ^ (t₀ + ε)), Fintype.sum_sum_type] at key
  simp [c] at key
  obtain ⟨q, hq, hqP⟩ := neg_of_partition_lt_one hF hs0 (k := k) (by
    rw [partition] at hn ⊢
    linarith [pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (Fintype.card ι : ℝ)) hup) k])
  exact ⟨p, q, hp, hq, hpP, hqP⟩

end SmoothDimensionDrop.RepeatedWordPressure
