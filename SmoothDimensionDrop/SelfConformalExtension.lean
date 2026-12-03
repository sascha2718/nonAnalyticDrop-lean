module

public import SmoothDimensionDrop.RepeatedWordPressure
public import SmoothDimensionDrop.StrongSeparation
public import SmoothDimensionDrop.BumpStep
public import SmoothDimensionDrop.BumpLimit
public import SmoothDimensionDrop.SparseCover
public import SmoothDimensionDrop.PositiveMeasure
public import SmoothDimensionDrop.ExtensionGeometry

@[expose] public section

/-! Proof of Theorem 1.2 from Lemma 2.1, the bump construction of Section 3.1, Lemma 3.1
and the positive-measure theorem. -/

namespace SmoothDimensionDrop.SelfConformalExtension

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- Admissibility is monotone in the size bound. -/
theorem adm_mono {m : ℕ} {δ δ' : ℝ} {b : Fin m → ℝ → ℝ} (hb : Bumps.Adm δ b) (hδ : δ ≤ δ') :
    Bumps.Adm δ' b := fun j =>
  ⟨(hb j).1, (hb j).2.1, fun x => ((hb j).2.2.1 x).trans hδ,
    fun x => ((hb j).2.2.2 x).trans hδ⟩

/-- On `I`, the derivative of a word map plus a smooth perturbation is the sum of the
derivatives. -/
theorem derivWithin_word_add {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (v : List ι) {b : ℝ → ℝ} (hb : Differentiable ℝ b)
    {x : ℝ} (hx : x ∈ I) :
    derivWithin (fun y => wordMap f v y + b y) I x = derivWithin (wordMap f v) I x + deriv b x := by
  have hu : UniqueDiffWithinAt ℝ I x := uniqueDiffOn_Icc_zero_one x hx
  rw [derivWithin_fun_add
    ((IntervalGeometry.word_contDiffOn hf v).differentiableOn one_ne_zero x hx)
    (hb x).differentiableWithinAt, (hb x).derivWithin hu]

/-- Theorem 1.2. A strongly separated system of `C^(1+α)` contractions of `I` whose
attractor `K'` has Hausdorff dimension `s ∈ (0,1)` extends, for every `t₀ > s` and `ε > 0`,
by smooth perturbations of a single word map to a system with attractor `K ⊇ K'` and no
exact overlaps, with `s < dim_H K < min {s + ε, 1, t₀}`, zero Hausdorff measure in its
dimension, and pressure zero in `(t₀, t₀ + ε)`. -/
theorem dimension_drop_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) (f : ι → ℝ → ℝ)
    (hf : ∀ i, RegularBranch α (f i)) (K' : Set ℝ) (hK' : IsAttractor f K')
    (hsep : StrongSeparation f K') (s t₀ ε : ℝ) (hs : 0 < s) (hs₁ : s < 1)
    (hdim : dimH K' = ENNReal.ofReal s) (ht₀ : s < t₀) (hε : 0 < ε) :
    ∃ (M : ℕ) (g : Fin M → ℝ → ℝ) (v : List ι) (K : Set ℝ) (t p : ℝ),
      (∀ j, RegularBranch α (g j)) ∧ IsAttractor (Sum.elim f g) K ∧
      K' ⊆ K ∧ ¬ HasExactOverlap (Sum.elim f g) K ∧
      dimH K = ENNReal.ofReal t ∧ s < t ∧ t < min (s + ε) (min 1 t₀) ∧
      Measure.hausdorffMeasure t K = 0 ∧
      t₀ < p ∧ p < t₀ + ε ∧ IntervalPressure (Sum.elim f g) p 0 ∧
      v ≠ [] ∧ ∀ j, ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, |b x| ≤ ε ∧ |deriv b x| ≤ ε) ∧
        ∀ x ∈ I, g j x = wordMap f v x + b x := by
  have ht₀pos : 0 < t₀ := hs.trans ht₀
  -- Step 1: `K'` is infinite.
  have hinf : K'.Infinite := StrongSep.infinite_of_dimH hs hdim
  -- Step 2: the pressure of the original system at `t₀` is negative.
  have hdimt₀ : dimH K' < ENNReal.ofReal t₀ := by
    rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff ht₀pos).mpr ht₀
  obtain ⟨ℓ₀, -, hℓ₀⟩ := StrongSep.exists_partition_lt hα hf hK' hsep hdimt₀ one_pos
  obtain ⟨p₀, hp₀, hP₀⟩ := PressureFunction.neg_of_partition_lt_one
    (fun i => (hf i).biLipContraction) ht₀pos.le (k := ℓ₀) hℓ₀
  -- Step 3: Lemma 2.1.
  obtain ⟨v, m, δP, hv, -, hδP, hpress⟩ :=
    RepeatedWordPressure.repeated_word_pressure hα hf ht₀pos hP₀ hp₀ hε
  -- Step 4: the exponent `q` and Lemma 3.1.
  set r := min (s + ε) (min 1 t₀) with hr
  have hsr : s < r := lt_min (by linarith) (lt_min hs₁ ht₀)
  set q := (s + r) / 2 with hq
  have hsq : s < q := by rw [hq]; linarith
  have hqr : q < r := by rw [hq]; linarith
  have hq0 : 0 < q := hs.trans hsq
  have hdimq : dimH K' < ENNReal.ofReal q := by
    rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hsq
  obtain ⟨ℓ, hℓ, hsum⟩ :=
    StrongSep.exists_partition_lt hα hf hK' hsep hdimq (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨L, -, hLprop⟩ := SparseCover.hausdorffMeasure_eq_zero hf hq0 hℓ hsum v hv m
  -- Step 5: the bump construction.
  obtain ⟨δs, hδs, hreg, hstep, hstab⟩ :=
    Bumps.exists_threshold hα hα₁ hf hK' hsep hinf hv m
  set δ₀ := min δs (min δP ε) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδs (lt_min hδP hε)
  have hδ₀s : δ₀ ≤ δs := min_le_left _ _
  have hδ₀P : δ₀ ≤ δP := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀ε : δ₀ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, U, hadm, hvanish, hdiam, hnoret, hsepw⟩ :=
    Bumps.exists_limit hstep hstab hK'.subset_I hδ₀pos hδ₀s L
  set g : Fin m → ℝ → ℝ := fun j x => wordMap f v x + b j x with hg
  have hgreg : ∀ j, RegularBranch α (g j) := hreg b (adm_mono hadm hδ₀s)
  have hFreg : ∀ i, RegularBranch α (Sum.elim f g i) := by
    rintro (i | j)
    · exact hf i
    · exact hgreg j
  have hFB : ∀ i, BiLipContraction (Sum.elim f g i) := fun i => (hFreg i).biLipContraction
  obtain ⟨K, hK⟩ := ExtensionGeometry.exists_attractor hFreg
  -- Step 6: `K' ⊆ K`.
  have hKK : K' ⊆ K :=
    ExtensionGeometry.subset_of_invariant hf hK' hK.isCompact.isClosed hK.nonempty hK.subset_I
      (fun i _ hx => hK.wordMap_mem [Sum.inl i] hx)
  -- Step 7: no exact overlaps.
  have hno : ¬ HasExactOverlap (Sum.elim f g) K := by
    rintro ⟨u, w, huw, heq⟩
    obtain ⟨x, hx, hne⟩ := hsepw u w huw
    exact hne (heq (hKK hx))
  -- Step 8: the zero of the pressure.
  have hbdiff : ∀ j, Differentiable ℝ (b j) := fun j => (hadm j).1.differentiable (by simp)
  have hclose : ∀ j, ∀ x ∈ I, |g j x - wordMap f v x| ≤ δP ∧
      |derivWithin (g j) I x - derivWithin (wordMap f v) I x| ≤ δP := by
    intro j x hx
    refine ⟨?_, ?_⟩
    · simpa [hg] using ((hadm j).2.2.1 x).trans hδ₀P
    · rw [hg, derivWithin_word_add hf v (hbdiff j) hx, add_sub_cancel_left]
      exact ((hadm j).2.2.2 x).trans hδ₀P
  obtain ⟨p₁, q₁, hp₁, hq₁, hP₁, hQ₁⟩ :=
    hpress g (fun j => ⟨(hgreg j).1, (hgreg j).2.1, (hgreg j).2.2.2.1⟩) hclose
  obtain ⟨p, hp, hp', hpz⟩ :=
    PressureFunction.exists_zero_between hFB ht₀pos.le (by linarith) hP₁ hQ₁ hp₁ hq₁
  -- Step 9: `H^q(K) = 0`, hence `dim_H K ≤ q`.
  have hμq : Measure.hausdorffMeasure q K = 0 := by
    refine hLprop g U K hgreg hK (fun j x _ hxU => ?_) hdiam hnoret
    simp [hg, hvanish j x hxU]
  have hdimK : dimH K ≤ ENNReal.ofReal q :=
    dimH_le_of_hausdorffMeasure_ne_top (s := K) (d := q.toNNReal)
      (by rw [Real.coe_toNNReal q hq0.le, hμq]; exact ENNReal.zero_ne_top)
  have hne : dimH K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdimK
  set t := (dimH K).toReal with ht
  have hdimKt : dimH K = ENNReal.ofReal t := (ENNReal.ofReal_toReal hne).symm
  have htq : t ≤ q := ENNReal.toReal_le_of_le_ofReal hq0.le hdimK
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hst : s ≤ t := by
    have h := dimH_mono hKK
    rw [hdim, hdimKt] at h
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h
  have htr : t < r := htq.trans_lt hqr
  have ht1 : t < 1 := htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htt₀ : t < t₀ := htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htpos : 0 < t := hs.trans_le hst
  -- Step 10: `H^t(K) = 0`.
  obtain ⟨pt, hPt⟩ := PressureFunction.exists_pressure hFB ht0
  have hpt : p₁ < pt := PressureFunction.pressure_strictAnti hFB htt₀ hPt hP₁
  have hμt : Measure.hausdorffMeasure t K = 0 :=
    PositiveMeasure.hausdorffMeasure_eq_zero hα hFreg hK htpos ht1 hdimKt hno hPt (hp₁.trans hpt)
  -- Step 11: `s < t`.
  have hst' : s < t := by
    refine lt_of_le_of_ne hst fun hts => ?_
    apply StrongSep.hausdorffMeasure_ne_zero hα hf hK' hsep hs hdim
    rw [hts]
    exact measure_mono_null hKK hμt
  -- Step 12: assembly.
  refine ⟨m, g, v, K, t, p, hgreg, hK, hKK, hno, hdimKt, hst', htr, hμt, hp, hp', hpz, hv,
    fun j => ⟨b j, (hadm j).1, fun x => ⟨((hadm j).2.2.1 x).trans hδ₀ε,
      ((hadm j).2.2.2 x).trans hδ₀ε⟩, fun x _ => rfl⟩⟩

end SmoothDimensionDrop.SelfConformalExtension
