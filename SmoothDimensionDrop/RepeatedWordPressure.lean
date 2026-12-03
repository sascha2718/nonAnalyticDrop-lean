module

public import SmoothDimensionDrop.PressureFunction

@[expose] public section

/-! Lemma 2.1: adjoining sufficiently many copies of one long word map moves the zero of
the pressure into a prescribed interval, stably under small `C¹` perturbations of the copies. -/

namespace SmoothDimensionDrop.RepeatedWordPressure

open Set Filter Topology
open IntervalGeometry ConformalPressure PressureFunction

/-- A word over the old letters of `Sum.elim f g` has the word map of `f`. -/
theorem wordMap_elim_map_inl {ι κ : Type*} (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) (l : List ι) :
    wordMap (Sum.elim f g) (l.map Sum.inl) = wordMap f l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [wordMap_cons, ih]

/-- The Lipschitz constant of a word map is at most the product of bounds for its letters. -/
theorem intervalLip_wordMap_le_prod {κ : Type*} [Fintype κ] [Nonempty κ]
    {F : κ → ℝ → ℝ} (hF : ∀ a, BiLipContraction (F a)) (c : κ → ℝ)
    (hc : ∀ a, intervalLip (F a) ≤ c a) (l : List κ) :
    intervalLip (wordMap F l) ≤ (l.map c).prod := by
  induction l with
  | nil => simpa using intervalLip_le_one hF []
  | cons a l ih =>
    have h := intervalLip_append_le hF [a] l
    have h0 : 0 < intervalLip (F a) := intervalLip_pos hF [a]
    rw [List.singleton_append] at h
    rw [List.map_cons, List.prod_cons]
    exact h.trans (mul_le_mul (hc a) ih (intervalLip_pos hF l).le (h0.le.trans (hc a)))

/-- Splitting a sum over words in `ι ⊕ κ` into the words with letters in `ι` only and the
remaining words, on which `φ` is bounded by `ψ`. -/
theorem sum_le_old_add {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    (φ ψ : (Fin k → ι ⊕ κ) → ℝ) (h : ∀ w, φ w ≤ ψ w) :
    ∑ w, φ w ≤ ∑ u : Fin k → ι, φ (Sum.inl ∘ u) +
      (∑ w, ψ w - ∑ u : Fin k → ι, ψ (Sum.inl ∘ u)) := by
  classical
  let A : Finset (Fin k → ι ⊕ κ) := Finset.univ.image fun u : Fin k → ι => Sum.inl ∘ u
  have hA (χ : (Fin k → ι ⊕ κ) → ℝ) : ∑ w ∈ A, χ w = ∑ u : Fin k → ι, χ (Sum.inl ∘ u) :=
    Finset.sum_image fun u _ v _ huv => Sum.inl_injective.comp_left huv
  rw [← hA φ, ← hA ψ, ← Finset.sum_add_sum_compl A φ, ← Finset.sum_add_sum_compl A ψ]
  have := Finset.sum_le_sum fun w (_ : w ∈ Aᶜ) => h w
  linarith

/-- The level `k` partition sum of the system extended by maps `g j` with Lipschitz constants
at most `b`: the words over the old alphabet contribute `Z_k(s)`, and all other words together
contribute at most `(N + card κ · b ^ s) ^ k - N ^ k`. -/
theorem partition_elim_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} (hf : ∀ i, BiLipContraction (f i))
    (hg : ∀ j, BiLipContraction (g j)) {b s : ℝ} (hs : 0 ≤ s)
    (hgb : ∀ j, intervalLip (g j) ≤ b) (k : ℕ) :
    partition (Sum.elim f g) s k ≤ partition f s k +
      (((Fintype.card ι : ℝ) + Fintype.card κ * b ^ s) ^ k - (Fintype.card ι : ℝ) ^ k) := by
  classical
  have hF : ∀ a, BiLipContraction (Sum.elim f g a) := fun a => match a with
    | .inl i => hf i
    | .inr j => hg j
  let c : ι ⊕ κ → ℝ := Sum.elim (fun _ => 1) (fun _ => b)
  have hc : ∀ a, intervalLip (Sum.elim f g a) ≤ c a := fun a => match a with
    | .inl i => intervalLip_le_one hf [i]
    | .inr j => hgb j
  have hc0 : ∀ a, 0 ≤ c a := fun a => (intervalLip_pos hF [a]).le.trans (hc a)
  have key := sum_le_old_add
    (fun w : Fin k → ι ⊕ κ => intervalLip (wordMap (Sum.elim f g) (List.ofFn w)) ^ s)
    (fun w => ∏ i, c (w i) ^ s) (fun w => by
      rw [Real.finsetProd_rpow _ _ (fun i _ => hc0 (w i))]
      refine Real.rpow_le_rpow (intervalLip_pos hF _).le ?_ hs
      have := intervalLip_wordMap_le_prod hF c hc (List.ofFn w)
      rwa [List.map_ofFn, List.prod_ofFn] at this)
  have e1 : ∑ u : Fin k → ι,
      intervalLip (wordMap (Sum.elim f g) (List.ofFn (Sum.inl ∘ u))) ^ s = partition f s k := by
    unfold partition
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← List.map_ofFn, wordMap_elim_map_inl]
  have e2 : ∑ w : Fin k → ι ⊕ κ, ∏ i, c (w i) ^ s =
      ((Fintype.card ι : ℝ) + Fintype.card κ * b ^ s) ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) a => c a ^ s), Fin.prod_const,
      Fintype.sum_sum_type]
    simp [c]
  have e3 : ∑ u : Fin k → ι, ∏ i, c ((Sum.inl ∘ u) i) ^ s = (Fintype.card ι : ℝ) ^ k := by
    simp [c]
  rw [e1, e2, e3] at key
  exact key

/-- The numerical choices of the proof. For `0 < r ≤ 1`, take `m = ⌈2 (2D) ^ t₀ / r ^ t₀⌉₊`
copies and `δ = r / (2D)`. Then `m (r/D - δ) ^ t₀ > 1` and
`m (r + δ) ^ (t₀ + ε) ≤ 4 (2D) ^ t₀ 2 ^ (t₀ + ε) r ^ ε`. -/
theorem numerics {D t₀ ε r : ℝ} (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hε : 0 < ε) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    0 < ⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ ∧
      1 < (⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ : ℝ) * (r / D - r / (2 * D)) ^ t₀ ∧
      (⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ : ℝ) * (r + r / (2 * D)) ^ (t₀ + ε) ≤
        4 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε := by
  have hD0 : 0 < D := by linarith
  have hE : 1 ≤ (2 * D) ^ t₀ := Real.one_le_rpow (by linarith) ht₀.le
  have hE0 : 0 < (2 * D) ^ t₀ := by linarith
  have hrt : 0 < r ^ t₀ := Real.rpow_pos_of_pos hr _
  have hrt1 : r ^ t₀ ≤ 1 := Real.rpow_le_one hr.le hr1 ht₀.le
  have hKr : 0 < 2 * (2 * D) ^ t₀ / r ^ t₀ := by positivity
  have hm1 : 2 * (2 * D) ^ t₀ / r ^ t₀ ≤ ⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ := Nat.le_ceil _
  have hm2 : (⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ : ℝ) < 2 * (2 * D) ^ t₀ / r ^ t₀ + 1 :=
    Nat.ceil_lt_add_one hKr.le
  have hK1 : 1 ≤ 2 * (2 * D) ^ t₀ / r ^ t₀ := by rw [le_div_iff₀ hrt]; linarith
  refine ⟨Nat.ceil_pos.mpr hKr, ?_, ?_⟩
  · have he : r / D - r / (2 * D) = r / (2 * D) := by field_simp; ring
    rw [he, Real.div_rpow hr.le (by positivity)]
    calc (1 : ℝ) < 2 * (2 * D) ^ t₀ / r ^ t₀ * (r ^ t₀ / (2 * D) ^ t₀) := by
          field_simp; norm_num
      _ ≤ _ := by gcongr
  · have hδ : r + r / (2 * D) ≤ 2 * r := by
      have : r / (2 * D) ≤ r := div_le_self hr.le (by linarith)
      linarith
    have hpow : (r + r / (2 * D)) ^ (t₀ + ε) ≤ 2 ^ (t₀ + ε) * (r ^ t₀ * r ^ ε) := by
      rw [← Real.rpow_add hr, ← Real.mul_rpow (by norm_num) hr.le]
      exact Real.rpow_le_rpow (by positivity) hδ (by linarith)
    calc (⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ : ℝ) * (r + r / (2 * D)) ^ (t₀ + ε)
        ≤ (2 * (2 * (2 * D) ^ t₀ / r ^ t₀)) * (2 ^ (t₀ + ε) * (r ^ t₀ * r ^ ε)) := by
          gcongr
          linarith
      _ = _ := by field_simp; ring

/-- Some nonempty word has a Lipschitz constant in any prescribed neighbourhood of `0`. -/
theorem exists_word_of_eventually {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, BiLipContraction (f i)) {T : ℝ → Prop}
    (hT : ∀ᶠ r in 𝓝 0, T r) : ∃ v : List ι, v ≠ [] ∧ T (intervalLip (wordMap f v)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a, b, ha, hab, hb1, hw⟩ := exists_word_bounds hf
  let R : ℕ → ℝ := fun n => intervalLip (wordMap f (List.replicate (n + 1) i))
  have hR (n : ℕ) : R n ≤ b ^ (n + 1) := by
    simpa using (hw (List.replicate (n + 1) i)).2
  have hlim : Tendsto R atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (ha.le.trans hab) hb1).comp
        (tendsto_add_atTop_nat 1))
      (fun n => (intervalLip_pos hf _).le) hR
  obtain ⟨n, hn⟩ := (hlim.eventually hT).exists
  exact ⟨List.replicate (n + 1) i, by simp, hn⟩

/-- The Lipschitz constant of a word map is at most `D` times its derivative at any point. -/
theorem intervalLip_le_mul_deriv {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i)) {D : ℝ}
    (hdist : ∀ w : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f w) I x| ≤ D * |derivWithin (wordMap f w) I y|)
    (v : List ι) {x : ℝ} (hx : x ∈ I) :
    intervalLip (wordMap f v) ≤ D * |derivWithin (wordMap f v) I x| := by
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩
  · rintro _ ⟨y, hy, z, hz, hyz, rfl⟩
    obtain ⟨p, hp, heq⟩ := secant (word_contDiffOn hf v) hy hz
    rw [heq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hyz))]
    exact hdist v p hp x hx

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
  have hfB : ∀ i, BiLipContraction (f i) := fun i => (hf i).biLipContraction
  have hs0 : 0 ≤ t₀ + ε := by positivity
  -- A level `k` with `Z_k(t₀ + ε) < 1`.
  obtain ⟨p₁, hp₁⟩ := exists_pressure hfB hs0
  have hp₁neg : p₁ < 0 := (pressure_strictAnti hfB (by linarith) hp hp₁).trans hp₀
  obtain ⟨k, hk⟩ := ((partition_tendsto_zero hfB hp₁ hp₁neg).eventually
    (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨D, hD, hdist⟩ := bounded_distortion hα hf
  -- The choice of the word `v`.
  have hcont : Tendsto (fun r : ℝ => ((Fintype.card ι : ℝ) +
      4 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε) ^ k) (𝓝 0) (𝓝 ((Fintype.card ι : ℝ) ^ k)) := by
    have hc : Continuous fun r : ℝ => ((Fintype.card ι : ℝ) +
        4 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε) ^ k :=
      (continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hε.le))).pow k
    simpa [Real.zero_rpow hε.ne'] using hc.tendsto 0
  obtain ⟨v, hv, hvr⟩ := exists_word_of_eventually hfB
    (hcont.eventually (gt_mem_nhds (lt_add_of_pos_right _ (sub_pos.mpr hk))))
  have hr : 0 < intervalLip (wordMap f v) := intervalLip_pos hfB v
  obtain ⟨hm, hlow, hup⟩ := numerics hD ht₀ hε hr (intervalLip_le_one hfB v)
  set r := intervalLip (wordMap f v) with hr_def
  set m := ⌈2 * (2 * D) ^ t₀ / r ^ t₀⌉₊ with hm_def
  have hD0 : 0 < D := by linarith
  refine ⟨v, m, r / (2 * D), hv, hm, by positivity, fun g hg hgv => ?_⟩
  -- Derivative bounds for the new maps.
  have hglow : ∀ j, ∀ x ∈ I, r / D - r / (2 * D) ≤ |derivWithin (g j) I x| := by
    intro j x hx
    have h1 : r / D ≤ |derivWithin (wordMap f v) I x| := by
      rw [div_le_iff₀ hD0, mul_comm]
      exact intervalLip_le_mul_deriv hf hdist v hx
    have h2 := abs_sub_abs_le_abs_sub (derivWithin (wordMap f v) I x) (derivWithin (g j) I x)
    rw [abs_sub_comm] at h2
    linarith [(hgv j x hx).2]
  have hgup : ∀ j, intervalLip (g j) ≤ r + r / (2 * D) := by
    intro j
    refine intervalLip_le_of_deriv_le (hg j).2.1 fun x hx => ?_
    have h1 : |derivWithin (wordMap f v) I x| ≤ r := derivative_le_lip (word_contDiffOn hf v) hx
    have h2 := abs_sub_abs_le_abs_sub (derivWithin (g j) I x) (derivWithin (wordMap f v) I x)
    linarith [(hgv j x hx).2]
  have hc0 : 0 < r / D - r / (2 * D) := by
    rw [show r / D - r / (2 * D) = r / (2 * D) by field_simp; ring]
    positivity
  have hgB : ∀ j, BiLipContraction (g j) := fun j => (hg j).biLipContraction hc0 (hglow j)
  have hF : ∀ a, BiLipContraction (Sum.elim f g a) := fun a => match a with
    | .inl i => hfB i
    | .inr j => hgB j
  -- Positive pressure at `t₀` from the new letters.
  obtain ⟨p, hp, hpP⟩ := pos_of_lower_bound hF ht₀.le hc0
    (Finset.univ.map Function.Embedding.inr)
    (by
      intro a ha x hx y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp ha
      exact mul_abs_sub_le_of_le_deriv (hg j).2.1 (hglow j) hx hy)
    (by simpa using hlow)
  -- Negative pressure at `t₀ + ε` from the level `k` partition sum.
  have hlt : partition (Sum.elim f g) (t₀ + ε) k < 1 := by
    have h1 := partition_elim_le hfB hgB hs0 hgup k
    have h2 : ((Fintype.card ι : ℝ) + Fintype.card (Fin m) * (r + r / (2 * D)) ^ (t₀ + ε)) ^ k ≤
        ((Fintype.card ι : ℝ) + 4 * (2 * D) ^ t₀ * 2 ^ (t₀ + ε) * r ^ ε) ^ k := by
      rw [Fintype.card_fin]
      gcongr
    linarith
  obtain ⟨q, hq, hqP⟩ := neg_of_partition_lt_one hF hs0 hlt
  exact ⟨p, q, hp, hq, hpP, hqP⟩

end SmoothDimensionDrop.RepeatedWordPressure
