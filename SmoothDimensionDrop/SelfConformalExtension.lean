module

public import SmoothDimensionDrop.BumpLimit
public import SmoothDimensionDrop.BumpStepCore
public import SmoothDimensionDrop.PositiveMeasure
public import SmoothDimensionDrop.RepeatedWordPressure
public import SmoothDimensionDrop.SparseCover

@[expose] public section

/-! Proof of Theorem 1.2 from Lemma 2.1, the bump construction of Section 3.1, Lemma 3.1
and the positive-measure theorem. -/

namespace SmoothDimensionDrop.SelfConformalExtension

open MeasureTheory
open scoped ContDiff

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
  have hlt {x : ℝ} (hx : s < x) : dimH K' < ENNReal.ofReal x := by
    rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hx)).mpr hx
  -- Step 1: the pressure of the original system at `t₀` is negative.
  obtain ⟨ℓ₀, -, hℓ₀⟩ := StrongSep.exists_partition_lt hα hf hK' hsep (hlt ht₀) one_pos
  obtain ⟨p₀, hp₀, hP₀⟩ := PressureFunction.neg_of_partition_lt_one
    (fun i => (hf i).c1Branch) ht₀pos.le (k := ℓ₀) hℓ₀
  -- Step 2: Lemma 2.1.
  obtain ⟨v, m, δP, hv, -, hδP, hpress⟩ :=
    RepeatedWordPressure.repeated_word_pressure hα hf ht₀pos hP₀ hp₀ hε
  -- Step 3: an exponent `q` and Lemma 3.1.
  obtain ⟨q, hsq, hqr⟩ := exists_between (lt_min (by linarith) (lt_min hs₁ ht₀) :
    s < min (s + ε) (min 1 t₀))
  have hq0 : 0 < q := hs.trans hsq
  obtain ⟨ℓ, hℓ, hsum⟩ :=
    StrongSep.exists_partition_lt hα hf hK' hsep (hlt hsq) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨L, -, hLprop⟩ := SparseCover.hausdorffMeasure_eq_zero hf hq0 hℓ hsum v hv m
  -- Step 4: the bump construction.
  obtain ⟨δs, c', hS⟩ := BumpStepUniform.exists_setup hα hα₁ hf hK' hsep hv m
  set δ₀ := min δs (min δP ε)
  have hδ₀s : δ₀ ≤ δs := min_le_left _ _
  have hδ₀P : δ₀ ≤ δP := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀ε : δ₀ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, U, hadm, hvanish, hdiam, hnoret, hsepw⟩ :=
    Bumps.exists_limit (BumpStepCore.step hS fun hfin =>
      (ENNReal.ofReal_pos.2 hs).ne' (hdim ▸ hfin.dimH_zero)) (lt_min hS.pos (lt_min hδP hε)) hδ₀s L
  set g : Fin m → ℝ → ℝ := fun j x => wordMap f v x + b j x with hg
  have hgreg : ∀ j, RegularBranch α (g j) := hS.regular b (Bumps.adm_mono hadm hδ₀s)
  have hFreg : ∀ i, RegularBranch α (Sum.elim f g i) := Sum.forall.2 ⟨hf, hgreg⟩
  have hFB : ∀ i, C1Branch (Sum.elim f g i) := fun i => (hFreg i).c1Branch
  obtain ⟨K, hK⟩ := IntervalGeometry.exists_attractor hFreg
  -- Step 5: `K' ⊆ K`.
  have hKK : K' ⊆ K :=
    IntervalGeometry.subset_of_invariant hf hK' hK.isCompact.isClosed hK.nonempty hK.subset_I
      (fun i _ hx => hK.wordMap_mem [Sum.inl i] hx)
  -- Step 6: no exact overlaps.
  have hno : ¬ HasExactOverlap (Sum.elim f g) K := by
    rintro ⟨u, w, huw, heq⟩
    obtain ⟨x, hx, hne⟩ := hsepw u w huw
    exact hne (heq (hKK hx))
  -- Step 7: the zero of the pressure.
  have hclose : ∀ j, ∀ x ∈ I, |g j x - wordMap f v x| ≤ δP ∧
      |derivWithin (g j) I x - derivWithin (wordMap f v) I x| ≤ δP := by
    intro j x hx
    have hb := ((hadm j).1.differentiable (by simp) x)
    refine ⟨by simpa [hg] using ((hadm j).2.2.1 x).trans hδ₀P, ?_⟩
    rw [hg, derivWithin_fun_add
      ((IntervalGeometry.word_contDiffOn hf v).differentiableOn one_ne_zero x hx)
      hb.differentiableWithinAt, hb.derivWithin (uniqueDiffOn_Icc_zero_one x hx),
      add_sub_cancel_left]
    exact ((hadm j).2.2.2 x).trans hδ₀P
  obtain ⟨p₁, q₁, hp₁, hq₁, hP₁, hQ₁⟩ :=
    hpress g (fun j => ⟨(hgreg j).1, (hgreg j).2.1, (hgreg j).2.2.2.1⟩) hclose
  obtain ⟨p, hp, hp', hpz⟩ :=
    PressureFunction.exists_zero_between hFB ht₀pos.le (by linarith) hP₁ hQ₁ hp₁ hq₁
  -- Step 8: `H^q(K) = 0`, hence `dim_H K ≤ q`.
  have hμq : Measure.hausdorffMeasure q K = 0 := by
    refine hLprop g U K hgreg hK (fun j x _ hxU => ?_) hdiam hnoret
    simp [hg, hvanish j x hxU]
  have hdimK : dimH K ≤ ENNReal.ofReal q :=
    dimH_le_of_hausdorffMeasure_ne_top (s := K) (d := q.toNNReal)
      (by simp [Real.coe_toNNReal q hq0.le, hμq])
  set t := (dimH K).toReal
  have hdimKt : dimH K = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdimK)).symm
  have hst : s ≤ t := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [← hdim, ← hdimKt]; exact dimH_mono hKK)
  have htr : t < min (s + ε) (min 1 t₀) :=
    (ENNReal.toReal_le_of_le_ofReal hq0.le hdimK).trans_lt hqr
  -- Step 9: `H^t(K) = 0`.
  obtain ⟨pt, hPt⟩ := PressureFunction.exists_pressure hFB ENNReal.toReal_nonneg
  have hμt : Measure.hausdorffMeasure t K = 0 :=
    PositiveMeasure.hausdorffMeasure_eq_zero hα hFreg hK (hs.trans_le hst)
      (htr.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hdimKt hno hPt
      (hp₁.trans (PressureFunction.pressure_strictAnti hFB
        (htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hPt hP₁))
  -- Step 10: `s < t`.
  have hst' : s < t := lt_of_le_of_ne hst fun hts => StrongSep.hausdorffMeasure_ne_zero
    hα hf hK' hsep hs hdim (by rw [hts]; exact measure_mono_null hKK hμt)
  -- Step 11: assembly.
  refine ⟨m, g, v, K, t, p, hgreg, hK, hKK, hno, hdimKt, hst', htr, hμt, hp, hp', hpz, hv,
    fun j => ⟨b j, (hadm j).1, fun x => ⟨((hadm j).2.2.1 x).trans hδ₀ε,
      ((hadm j).2.2.2 x).trans hδ₀ε⟩, fun x _ => rfl⟩⟩

end SmoothDimensionDrop.SelfConformalExtension
