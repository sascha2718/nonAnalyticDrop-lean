module

public import SmoothDimensionDrop.NearIdentityChainsImage
public import SmoothDimensionDrop.NearIdentityChainsReal
public import SmoothDimensionDrop.PositiveMeasureDefs

@[expose] public section

/-! The induction step of the chain argument. A close pair `(u, w)` whose maps differ at a
point `y = f_c y'` of the attractor, with `‖c‖` comparable to `|f_w y - f_u y| / (ℓ ‖u‖)`,
turns a chain of spread `ℓ` into the union of its images under `f_{u c}` and `f_{w c}`. This
is a chain whose spread-to-gap ratio is larger by the factor `1 + c₀ / 2`. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry PositiveMeasure

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

/-- Real-variable form of the derivative window of the two maps in the step. -/
theorem deriv_window {κ μ X Y : ℝ} (hκ : 0 < κ)
    (h1 : X ≤ (1 + κ / 4) * μ) (h2 : μ ≤ (1 + κ / 4) * X) (h3 : |Y - X| ≤ κ / 2 * μ) :
    ((1 - κ) * μ ≤ X ∧ X ≤ (1 + κ) * μ) ∧ ((1 - κ) * μ ≤ Y ∧ Y ≤ (1 + κ) * μ) := by
  rw [abs_le] at h3
  have : (1 - κ / 4) * μ ≤ X := by nlinarith
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Real-variable form of the growth of the spread in the step. -/
theorem growth_real {κ c₀ m s ε L : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκc : 4 * κ ≤ c₀)
    (hm : 0 ≤ m) (hs : 2 * c₀ * m ≤ s) (hε : ε ≤ κ * s / 2) (hL : (1 - κ) * m ≤ L) :
    (1 + c₀ / 2) * ((1 + κ) * m) ≤ L + s - ε := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ c₀) hm]

variable {K : Set ℝ}

/-- The induction step. A pair `(u, w)` that is `κ a ℓ / (4 D^3)`-close and differs at a
point `y` of the attractor turns a chain of spread `ℓ = hi - lo ≤ ℓmax` into a chain of
spread at most `ℓmax` whose spread-to-gap ratio is larger by the factor `1 + c₀ / 2`. -/
theorem chain_step [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    (hK : IsAttractor f K) {a D κ c₀ ℓmax : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hD : 1 ≤ D) (hlow : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    (hc₀a : 4 * D ^ 3 * c₀ ≤ a) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκc : 4 * κ ≤ c₀)
    (hshort : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ ℓmax →
      |derivWithin (wordMap f V) I x| ≤ (1 + κ / 4) * |derivWithin (wordMap f V) I y|)
    {lo hi γ lamLo lamHi : ℝ} (hch : IsChain f lo hi γ lamLo lamHi) (hℓ : 0 < hi - lo)
    (hℓmax : hi - lo ≤ ℓmax) (hlamLo : 0 ≤ lamLo) {u w : List ι}
    (hclose : Close f (κ * a * (hi - lo) / (4 * D ^ 3)) u w) {y : ℝ} (hy : y ∈ K)
    (hne : wordMap f u y ≠ wordMap f w y) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ lo' hi' : ℝ,
      IsChain f lo' hi' γ ((1 - κ) * μ * lamLo) ((1 + κ) * μ * lamHi) ∧
      (1 + c₀ / 2) * ((1 + κ) * μ * (hi - lo)) ≤ hi' - lo' ∧ hi' - lo' ≤ ℓmax := by
  set ℓ := hi - lo
  set η := κ * a * ℓ / (4 * D ^ 3)
  set r := intervalLip (wordMap f u)
  set s := wordMap f w y - wordMap f u y
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hη : 4 * D ^ 3 * η = κ * a * ℓ := mul_div_cancel₀ _ (by positivity)
  have hη0 : 0 ≤ η := by positivity
  have hfB := fun i => (hf i).c1Branch
  have hr : 0 < r := intervalLip_pos hfB u
  have hr1 : r ≤ 1 := intervalLip_le_one hfB u
  have hs : 0 < |s| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hsη : |s| ≤ η * r := (abs_sub_comm _ _).trans_le (hclose y (hK.subset_I hy)).1
  have har : 0 < a * ℓ * r := by positivity
  -- The word `c`, with `‖c‖` comparable to `|s| / (ℓ ‖u‖)`.
  set ϱ := 2 * D ^ 3 * |s| / (a * ℓ * r) with hϱdef
  have hϱ : ϱ * (a * ℓ * r) = 2 * D ^ 3 * |s| := div_mul_cancel₀ _ har.ne'
  have hϱκ : ϱ ≤ κ / 2 := by
    rw [hϱdef, div_le_iff₀ har]
    linear_combination (2 * D ^ 3) * hsη + r / 2 * hη
  obtain ⟨c, ⟨y', hy', rfl⟩, hclow, hcup⟩ := exists_cylinder_scale hf hK ha ha1 hD hlow hdist hy
    (by positivity : 0 < ϱ) (by linarith)
  set Nc := intervalLip (wordMap f c)
  have hNc : 0 < Nc := intervalLip_pos hfB c
  have hc1 : a * ℓ * r * Nc ≤ 2 * D ^ 3 * |s| := by
    linarith [mul_le_mul_of_nonneg_left hcup har.le]
  have hJ := hch.1
  have hlo : lo ≤ hi := by linarith
  have hloI : lo ∈ I := hJ ⟨le_rfl, hlo⟩
  have hhiI : hi ∈ I := hJ ⟨hlo, le_rfl⟩
  have hy'I : y' ∈ I := hK.subset_I hy'
  -- The maps `A = f_{u c}` and `B = f_{w c}` differ by almost the constant `s`.
  set ε := η * r * Nc
  have hdiff : ∀ ξ ∈ I, |derivWithin (wordMap f (w ++ c)) I ξ -
      derivWithin (wordMap f (u ++ c)) I ξ| ≤ ε := by
    intro ξ hξ
    rw [word_derivative_append hf w c hξ, word_derivative_append hf u c hξ, ← sub_mul, abs_mul,
      abs_sub_comm]
    exact mul_le_mul (hclose _ (word_mapsTo hf c hξ)).2
      (derivative_le_lip (word_contDiffOn hf c) hξ) (abs_nonneg _) (by positivity)
  have hε : ∀ x ∈ I, |wordMap f (w ++ c) x - wordMap f (u ++ c) x - s| ≤ ε := by
    intro x hx
    have hd (V : List ι) := (word_contDiffOn hf V).differentiableOn one_ne_zero
    have h := (convex_Icc 0 1).norm_image_sub_le_of_norm_derivWithin_le
      ((hd (w ++ c)).sub (hd (u ++ c)))
      (fun ξ hξ => by rw [derivWithin_sub (hd _ ξ hξ) (hd _ ξ hξ)]; exact hdiff ξ hξ) hy'I hx
    simp only [Pi.sub_apply, wordMap_append, Function.comp_apply] at h ⊢
    exact h.trans (mul_le_of_le_one_right (by positivity) (Real.dist_le_of_mem_Icc_01 hx hy'I))
  have hεs : ε ≤ κ * |s| / 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a * ℓ)
    linear_combination η * hc1 + |s| / 2 * hη
  -- The derivative window of `A` and `B` on `[lo, hi]`.
  set μ₀ := |derivWithin (wordMap f (u ++ c)) I lo| with hμ₀def
  have hμ₀pos : 0 < μ₀ := abs_pos.mpr (word_derivative_ne_zero hf _ hloI)
  have hμ₀ : r * Nc ≤ D ^ 2 * μ₀ ∧ μ₀ ≤ r * Nc := by
    have hp : wordMap f c lo ∈ I := word_mapsTo hf c hloI
    rw [hμ₀def, word_derivative_append hf u c hloI, abs_mul]
    refine ⟨?_, mul_le_mul (derivative_le_lip (word_contDiffOn hf u) hp)
      (derivative_le_lip (word_contDiffOn hf c) hloI) (abs_nonneg _) hr.le⟩
    calc r * Nc ≤ (D * |derivWithin (wordMap f u) I (wordMap f c lo)|) *
          (D * |derivWithin (wordMap f c) I lo|) :=
          mul_le_mul (intervalLip_le_of_deriv (word_contDiffOn hf u) fun z hz => hdist u z hz _ hp)
            (intervalLip_le_of_deriv (word_contDiffOn hf c) fun z hz => hdist c z hz _ hloI)
            hNc.le (by positivity)
      _ = _ := by ring
  have hsμ : 2 * |s| ≤ μ₀ * ℓ := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < D ^ 3)
    linear_combination (ℓ * r) * hclow + (D * ℓ) * hμ₀.1 - hϱ
  have hεμ : ε ≤ κ / 2 * μ₀ := by
    have hℓ1 : ℓ ≤ 1 := by linarith [hloI.1, hhiI.2]
    linarith [mul_le_mul_of_nonneg_left hsμ hκ.le, mul_nonneg hκ.le hμ₀pos.le,
      mul_le_mul_of_nonneg_left hℓ1 (mul_nonneg hκ.le hμ₀pos.le)]
  have hAB : ∀ ξ ∈ Icc lo hi,
      ((1 - κ) * μ₀ ≤ |derivWithin (wordMap f (u ++ c)) I ξ| ∧
        |derivWithin (wordMap f (u ++ c)) I ξ| ≤ (1 + κ) * μ₀) ∧
      ((1 - κ) * μ₀ ≤ |derivWithin (wordMap f (w ++ c)) I ξ| ∧
        |derivWithin (wordMap f (w ++ c)) I ξ| ≤ (1 + κ) * μ₀) := by
    intro ξ hξ
    have hξI := hJ hξ
    have hd : |ξ - lo| ≤ ℓmax := by
      rw [abs_of_nonneg (by linarith [hξ.1])]
      linarith [hξ.2]
    exact deriv_window hκ (hshort _ ξ hξI lo hloI hd)
      (hshort _ lo hloI ξ hξI (by rwa [abs_sub_comm]))
      ((abs_abs_sub_abs_le_abs_sub _ _).trans ((hdiff ξ hξI).trans hεμ))
  have hAimg := image_dense hf hch hlo hlamLo (u ++ c) fun ξ hξ => (hAB ξ hξ).1
  have hBimg := image_dense hf hch hlo hlamLo (w ++ c) fun ξ hξ => (hAB ξ hξ).2
  have hA := word_contDiffOn hf (u ++ c)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ (derivWithin (wordMap f (u ++ c)) I)
    (sub_pos.mp hℓ) (hA.continuousOn.mono hJ) fun ξ hξ =>
      (hA.differentiableOn one_ne_zero ξ (hJ (Ioo_subset_Icc_self hξ))).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hloI.1.trans_lt hξ.1) (hξ.2.trans_le hhiI.2))
  obtain ⟨⟨hz1, hz2⟩, -⟩ := hAB z (Ioo_subset_Icc_self hz)
  have hL : |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| =
      |derivWithin (wordMap f (u ++ c)) I z| * ℓ := by
    rw [he, abs_div, abs_of_pos hℓ, div_mul_cancel₀ _ hℓ.ne']
  -- The two image intervals overlap.
  have hover : |s| + ε ≤ |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| := by
    rw [hL]
    linarith [mul_le_mul_of_nonneg_right hz1 hℓ.le, mul_le_mul_of_nonneg_left hsμ hκ.le,
      mul_le_mul_of_nonneg_right hκ1 (by positivity : (0 : ℝ) ≤ μ₀ * ℓ)]
  obtain ⟨lo', hi', hsubA, hsubB, hcover, hlen1, hlen2⟩ := overlap
    (hεs.trans (by linarith [mul_le_mul_of_nonneg_right hκ1 (abs_nonneg s)]))
    (hε lo hloI) (hε hi hhiI) hover
  refine ⟨μ₀, hμ₀pos, lo', hi', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · rcases hcover x hx with h | h <;>
      exact uIcc_subset_Icc (word_mapsTo hf _ hloI) (word_mapsTo hf _ hhiI) h
  · rcases hcover x hx with h | h
    exacts [(hAimg x h).imp fun W hW => ⟨hsubA hW.1, hW.2⟩,
      (hBimg x h).imp fun W hW => ⟨hsubB hW.1, hW.2⟩]
  · -- Growth of the spread.
    have hs2 : 2 * c₀ * (μ₀ * ℓ) ≤ |s| := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * D ^ 3)
      linear_combination (μ₀ * ℓ) * hc₀a + (a * ℓ) * hμ₀.2 + hc1
    have h := growth_real hκ hκ1 hκc (by positivity) hs2 hεs
      (L := |derivWithin (wordMap f (u ++ c)) I z| * ℓ)
      (by linarith [mul_le_mul_of_nonneg_right hz1 hℓ.le])
    linarith
  · -- The new spread is at most `ℓ`.
    have hμκ : μ₀ ≤ κ / 2 :=
      hμ₀.2.trans ((mul_le_of_le_one_left hNc.le hr1).trans (hcup.trans hϱκ))
    have hsκ : |s| ≤ κ * ℓ / 4 := by
      linarith [mul_le_mul_of_nonneg_left hr1 hη0, mul_le_mul_of_nonneg_left hD3 hη0,
        mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ κ * ℓ)]
    have hz3 : |derivWithin (wordMap f (u ++ c)) I z| ≤ 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_left hμκ hκ.le, mul_le_mul_of_nonneg_left hκ1 hκ.le]
    linarith [mul_le_mul_of_nonneg_right hz3 hℓ.le, mul_le_mul_of_nonneg_right hκ1 hℓ.le,
      mul_le_mul_of_nonneg_right hκ1 (abs_nonneg s)]

end SmoothDimensionDrop.NearIdentityChains
