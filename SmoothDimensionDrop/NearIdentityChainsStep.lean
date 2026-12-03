module

public import SmoothDimensionDrop.NearIdentityChainsImage

@[expose] public section

/-! The induction step of the chain argument. A close pair `(u, w)` whose maps differ at a
point `y = f_c y'` of the attractor, with `‖c‖` comparable to `|f_w y - f_u y| / (ℓ ‖u‖)`,
turns a chain of spread `ℓ` into the union of its images under `f_{u c}` and `f_{w c}`. This
is a chain whose spread-to-gap ratio is larger by the factor `1 + c₀ / 2`. -/

namespace SmoothDimensionDrop.NearIdentityChains

open Set
open IntervalGeometry PositiveMeasure

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ}

theorem close_nonneg (hf : ∀ i, RegularBranch α (f i)) {η : ℝ} {u w : List ι}
    (hclose : Close f η u w) : 0 ≤ η := by
  have h := (hclose 0 ⟨le_rfl, zero_le_one⟩).1
  have hr := lip_pos hf u
  by_contra hη
  nlinarith [abs_nonneg (wordMap f u 0 - wordMap f w 0), not_le.mp hη]

/-- The difference `f_w - f_u` of a close pair is `η ‖u‖`-Lipschitz on `I`. -/
theorem close_sub_lip (hf : ∀ i, RegularBranch α (f i)) {η : ℝ} {u w : List ι}
    (hclose : Close f η u w) {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) :
    |(wordMap f w x - wordMap f u x) - (wordMap f w x' - wordMap f u x')| ≤
      η * intervalLip (wordMap f u) * |x - x'| := by
  have hc : ContDiffOn ℝ 1 (wordMap f w - wordMap f u) I :=
    (word_contDiffOn hf w).sub (word_contDiffOn hf u)
  have h := abs_sub_le_of_deriv hc hx' hx (M := η * intervalLip (wordMap f u)) (by
    intro z hz
    have hzI : z ∈ I := uIcc_subset_Icc hx' hx hz
    rw [derivWithin_sub ((word_contDiffOn hf w).differentiableOn one_ne_zero z hzI)
      ((word_contDiffOn hf u).differentiableOn one_ne_zero z hzI), abs_sub_comm]
    exact (hclose z hzI).2)
  simpa only [Pi.sub_apply] using h

/-- The derivatives of `f_{w c}` and `f_{u c}` differ by at most `η D |f_{u c}'|`. -/
theorem close_deriv_compare (hf : ∀ i, RegularBranch α (f i)) {D : ℝ}
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    {η : ℝ} {u w : List ι} (hclose : Close f η u w) (c : List ι) {ξ : ℝ} (hξ : ξ ∈ I) :
    |derivWithin (wordMap f (w ++ c)) I ξ - derivWithin (wordMap f (u ++ c)) I ξ| ≤
      η * D * |derivWithin (wordMap f (u ++ c)) I ξ| := by
  have hp : wordMap f c ξ ∈ I := word_mapsTo hf c hξ
  have hη := close_nonneg hf hclose
  rw [deriv_append hf w c hξ, deriv_append hf u c hξ, ← sub_mul, abs_mul, abs_mul, abs_sub_comm]
  calc _ ≤ η * intervalLip (wordMap f u) * |derivWithin (wordMap f c) I ξ| :=
        mul_le_mul_of_nonneg_right (hclose _ hp).2 (abs_nonneg _)
    _ ≤ η * (D * |derivWithin (wordMap f u) I (wordMap f c ξ)|) *
          |derivWithin (wordMap f c) I ξ| := by
        gcongr
        exact lip_le_deriv hf hdist u hp
    _ = _ := by ring

/-- Real-variable form of the derivative window of the two maps in the step. -/
theorem deriv_window {κ μ X Y : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hX : 0 ≤ X) (hμ : 0 ≤ μ)
    (h1 : X ≤ (1 + κ / 4) * μ) (h2 : μ ≤ (1 + κ / 4) * X) (h3 : Y ≤ X + κ / 2 * X)
    (h4 : X - κ / 2 * X ≤ Y) :
    ((1 - κ) * μ ≤ X ∧ X ≤ (1 + κ) * μ) ∧ ((1 - κ) * μ ≤ Y ∧ Y ≤ (1 + κ) * μ) := by
  have hl : (1 - κ) * μ ≤ (1 - κ) * ((1 + κ / 4) * X) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hu : (1 + κ / 2) * X ≤ (1 + κ / 2) * ((1 + κ / 4) * μ) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hκX : 0 ≤ κ * X := mul_nonneg hκ.le hX
  have hκκX : 0 ≤ κ * κ * X := mul_nonneg (mul_nonneg hκ.le hκ.le) hX
  have hκμ : 0 ≤ κ * μ := mul_nonneg hκ.le hμ
  have hκκμ : κ * κ * μ ≤ κ / 4 * μ := by
    have : κ * κ ≤ κ / 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hμ
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Real-variable form of the growth of the spread in the step. -/
theorem growth_real {κ c₀ m s ε L : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκc : 4 * κ ≤ c₀)
    (hm : 0 ≤ m) (hs : 2 * c₀ * m ≤ s) (hε : ε ≤ κ * s / 2) (hL : (1 - κ) * m ≤ L) :
    (1 + c₀ / 2) * ((1 + κ) * m) ≤ L + s - ε := by
  have h1 : (1 - κ / 2) * (2 * c₀ * m) ≤ (1 - κ / 2) * s :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have h2 : κ * (c₀ * m) ≤ 1 / 4 * (c₀ * m) :=
    mul_le_mul_of_nonneg_right hκ1 (mul_nonneg (by linarith) hm)
  have h3 : κ * m ≤ c₀ / 4 * m := mul_le_mul_of_nonneg_right (by linarith) hm
  nlinarith

variable {K : Set ℝ}

/-- The induction step. The hypotheses on `c` say that `‖c‖` is comparable to
`|f_w y - f_u y| / (ℓ ‖u‖)` where `y = f_c y'` and `ℓ = hi - lo`. -/
theorem chain_step (hf : ∀ i, RegularBranch α (f i)) (hK : IsAttractor f K) {z₀ : ℝ}
    (hz₀ : z₀ ∈ K) {a D κ c₀ ℓmax : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hD : 1 ≤ D)
    (hdist : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I,
      |derivWithin (wordMap f V) I x| ≤ D * |derivWithin (wordMap f V) I y|)
    (hlip1 : ∀ V : List ι, intervalLip (wordMap f V) ≤ 1)
    (hc₀a : 4 * D ^ 3 * c₀ ≤ a) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hκc : 4 * κ ≤ c₀)
    (hshort : ∀ V : List ι, ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ ℓmax →
      |derivWithin (wordMap f V) I x| ≤ (1 + κ / 4) * |derivWithin (wordMap f V) I y|)
    {lo hi g lamLo lamHi : ℝ} (hch : IsChain f z₀ lo hi g lamLo lamHi) (hℓ : 0 < hi - lo)
    (hℓmax : hi - lo ≤ ℓmax) (hlamLo : 0 ≤ lamLo)
    {η : ℝ} (hη1 : η * D ≤ κ / 2) (hη2 : 4 * D ^ 3 * η ≤ κ * a * (hi - lo))
    (hη3 : 5 * D ^ 3 * η ≤ a * ℓmax)
    {u w c : List ι} (hclose : Close f η u w) {y' : ℝ} (hy' : y' ∈ K)
    (hc1 : a * (hi - lo) * intervalLip (wordMap f u) * intervalLip (wordMap f c) ≤
      2 * D ^ 3 * |wordMap f w (wordMap f c y') - wordMap f u (wordMap f c y')|)
    (hc2 : 2 * D ^ 2 * |wordMap f w (wordMap f c y') - wordMap f u (wordMap f c y')| <
      (hi - lo) * intervalLip (wordMap f u) * intervalLip (wordMap f c)) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ lo' hi' : ℝ,
      IsChain f z₀ lo' hi' ((1 + κ) * μ * g) ((1 - κ) * μ * lamLo) ((1 + κ) * μ * lamHi) ∧
      (1 + c₀ / 2) * ((1 + κ) * μ * (hi - lo)) ≤ hi' - lo' ∧ hi' - lo' ≤ ℓmax := by
  set ℓ := hi - lo with hℓdef
  set r := intervalLip (wordMap f u) with hrdef
  set Nc := intervalLip (wordMap f c) with hNcdef
  set y := wordMap f c y' with hydef
  set s := wordMap f w y - wordMap f u y with hsdef
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hr : 0 < r := lip_pos hf u
  have hr1 : r ≤ 1 := hlip1 u
  have hNc : 0 < Nc := lip_pos hf c
  have hJ := hch.1
  have hlo : lo ≤ hi := by linarith
  have hloI : lo ∈ I := hJ ⟨le_rfl, hlo⟩
  have hhiI : hi ∈ I := hJ ⟨hlo, le_rfl⟩
  have hy'I : y' ∈ I := hK.subset_I hy'
  have hz₀I : z₀ ∈ I := hK.subset_I hz₀
  have hη0 : 0 ≤ η := close_nonneg hf hclose
  -- The difference `e = f_w - f_u` is almost constant on `f_c(I)`.
  set ε := η * r * Nc with hεdef
  have hε : ∀ x ∈ I, |(wordMap f w (wordMap f c x) - wordMap f u (wordMap f c x)) - s| ≤ ε := by
    intro x hx
    have h1 := close_sub_lip hf hclose (word_mapsTo hf c hx) (word_mapsTo hf c hy'I)
    have hxy : |x - y'| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hx.2, hy'I.1], by linarith [hy'I.2, hx.1]⟩
    have h2 : |wordMap f c x - wordMap f c y'| ≤ Nc :=
      (lip_bound (word_contDiffOn hf c) hx hy'I).trans
        (by simpa using mul_le_mul_of_nonneg_left hxy hNc.le)
    calc _ ≤ η * r * |wordMap f c x - wordMap f c y'| := h1
      _ ≤ η * r * Nc := mul_le_mul_of_nonneg_left h2 (mul_nonneg hη0 hr.le)
  have hεs : ε ≤ κ * |s| / 2 := by
    have h : a * ℓ * ε ≤ a * ℓ * (κ * |s| / 2) := by
      calc a * ℓ * ε = η * (a * ℓ * r * Nc) := by ring
        _ ≤ η * (2 * D ^ 3 * |s|) := mul_le_mul_of_nonneg_left hc1 hη0
        _ = (4 * D ^ 3 * η) * |s| / 2 := by ring
        _ ≤ (κ * a * ℓ) * |s| / 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h (mul_pos ha hℓ)
  have hsη : |s| ≤ η * r := by
    rw [hsdef, abs_sub_comm]
    exact (hclose y (word_mapsTo hf c hy'I)).1
  -- The two maps `A = f_{u c}` and `B = f_{w c}`.
  set μ₀ := |derivWithin (wordMap f (u ++ c)) I lo| with hμ₀def
  have hμ₀pos : 0 < μ₀ := abs_pos.mpr (deriv_ne_zero hf _ hloI)
  have hμ₀ : r * Nc ≤ D ^ 2 * μ₀ ∧ μ₀ ≤ r * Nc := by
    have hp : wordMap f c lo ∈ I := word_mapsTo hf c hloI
    rw [hμ₀def, deriv_append hf u c hloI, abs_mul]
    have h1 := lip_le_deriv hf hdist u hp
    have h2 := lip_le_deriv hf hdist c hloI
    have h3 := deriv_le_lip hf u hp
    have h4 := deriv_le_lip hf c hloI
    refine ⟨?_, mul_le_mul h3 h4 (abs_nonneg _) hr.le⟩
    calc r * Nc ≤ (D * |derivWithin (wordMap f u) I (wordMap f c lo)|) *
          (D * |derivWithin (wordMap f c) I lo|) := mul_le_mul h1 h2 hNc.le (by positivity)
      _ = _ := by ring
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
    have h1 := hshort (u ++ c) ξ hξI lo hloI hd
    have h2 := hshort (u ++ c) lo hloI ξ hξI (by rwa [abs_sub_comm])
    have h3 := close_deriv_compare hf hdist hclose c hξI
    have h4 : η * D * |derivWithin (wordMap f (u ++ c)) I ξ| ≤
        κ / 2 * |derivWithin (wordMap f (u ++ c)) I ξ| :=
      mul_le_mul_of_nonneg_right hη1 (abs_nonneg _)
    have h5 := abs_sub_abs_le_abs_sub (derivWithin (wordMap f (w ++ c)) I ξ)
      (derivWithin (wordMap f (u ++ c)) I ξ)
    have h6 := abs_sub_abs_le_abs_sub (derivWithin (wordMap f (u ++ c)) I ξ)
      (derivWithin (wordMap f (w ++ c)) I ξ)
    rw [abs_sub_comm] at h6
    exact deriv_window hκ hκ1 (abs_nonneg _) hμ₀pos.le h1 h2 (by linarith) (by linarith)
  have hAimg := image_dense hf hz₀I hch hlo hlamLo (u ++ c) (fun ξ hξ => (hAB ξ hξ).1)
  have hBimg := image_dense hf hz₀I hch hlo hlamLo (w ++ c) (fun ξ hξ => (hAB ξ hξ).2)
  have hAlen := image_length hf hJ hlo (u ++ c) (fun ξ hξ => (hAB ξ hξ).1)
  -- The two image intervals overlap.
  have hb₁ : |wordMap f (w ++ c) lo - wordMap f (u ++ c) lo - s| ≤ ε := by
    rw [wordMap_append_apply, wordMap_append_apply]; exact hε lo hloI
  have hb₂ : |wordMap f (w ++ c) hi - wordMap f (u ++ c) hi - s| ≤ ε := by
    rw [wordMap_append_apply, wordMap_append_apply]; exact hε hi hhiI
  have hεs' : ε ≤ |s| := by nlinarith [abs_nonneg s]
  have hμℓ : 2 * |s| < μ₀ * ℓ := by
    have h : D ^ 2 * (2 * |s|) < D ^ 2 * (μ₀ * ℓ) := by
      calc D ^ 2 * (2 * |s|) = 2 * D ^ 2 * |s| := by ring
        _ < ℓ * r * Nc := hc2
        _ = (r * Nc) * ℓ := by ring
        _ ≤ (D ^ 2 * μ₀) * ℓ := mul_le_mul_of_nonneg_right hμ₀.1 hℓ.le
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h (by positivity)
  have hover : |s| + ε ≤ |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| := by
    have h : (1 - κ) * (2 * |s|) ≤ (1 - κ) * (μ₀ * ℓ) :=
      mul_le_mul_of_nonneg_left hμℓ.le (by linarith)
    nlinarith [abs_nonneg s, hAlen.1]
  obtain ⟨lo', hi', hsubA, hsubB, hcover, hlen1, hlen2⟩ := overlap hεs' hb₁ hb₂ hover
  have hAI : uIcc (wordMap f (u ++ c) lo) (wordMap f (u ++ c) hi) ⊆ I :=
    uIcc_subset_Icc (word_mapsTo hf _ hloI) (word_mapsTo hf _ hhiI)
  have hBI : uIcc (wordMap f (w ++ c) lo) (wordMap f (w ++ c) hi) ⊆ I :=
    uIcc_subset_Icc (word_mapsTo hf _ hloI) (word_mapsTo hf _ hhiI)
  refine ⟨μ₀, hμ₀pos, lo', hi', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · rcases hcover x hx with h | h
    · exact hAI h
    · exact hBI h
  · rcases hcover x hx with h | h
    · obtain ⟨W, h1, h2, h3, h4⟩ := hAimg x h
      exact ⟨W, hsubA h1, h2, h3, h4⟩
    · obtain ⟨W, h1, h2, h3, h4⟩ := hBimg x h
      exact ⟨W, hsubB h1, h2, h3, h4⟩
  · -- Growth of the spread.
    have hs2 : 2 * c₀ * (μ₀ * ℓ) ≤ |s| := by
      have h : (2 * D ^ 3) * (2 * c₀ * (μ₀ * ℓ)) ≤ (2 * D ^ 3) * |s| := by
        calc (2 * D ^ 3) * (2 * c₀ * (μ₀ * ℓ)) = (4 * D ^ 3 * c₀) * (μ₀ * ℓ) := by ring
          _ ≤ a * (μ₀ * ℓ) := mul_le_mul_of_nonneg_right hc₀a (by positivity)
          _ ≤ a * ((r * Nc) * ℓ) := by gcongr; exact hμ₀.2
          _ = a * ℓ * r * Nc := by ring
          _ ≤ _ := hc1
      exact le_of_mul_le_mul_left h (by positivity)
    have hL : (1 - κ) * (μ₀ * ℓ) ≤ |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| := by
      linarith [hAlen.1]
    have h := growth_real hκ hκ1 hκc (by positivity) hs2 hεs hL
    calc (1 + c₀ / 2) * ((1 + κ) * μ₀ * ℓ) = (1 + c₀ / 2) * ((1 + κ) * (μ₀ * ℓ)) := by ring
      _ ≤ _ := h
      _ ≤ hi' - lo' := hlen1
  · -- The new spread is at most `ℓmax`.
    have hA : a * |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| ≤ (1 + κ) * (2 * D ^ 3 * |s|) := by
      calc a * |wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| ≤ a * ((1 + κ) * μ₀ * ℓ) :=
            mul_le_mul_of_nonneg_left hAlen.2 ha.le
        _ = (1 + κ) * (a * (μ₀ * ℓ)) := by ring
        _ ≤ (1 + κ) * (a * ((r * Nc) * ℓ)) := by gcongr; exact hμ₀.2
        _ = (1 + κ) * (a * ℓ * r * Nc) := by ring
        _ ≤ _ := by gcongr
    have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
    have has : a * |s| ≤ D ^ 3 * |s| :=
      mul_le_mul_of_nonneg_right (ha1.trans hD3) (abs_nonneg _)
    have hsr : D ^ 3 * |s| ≤ D ^ 3 * η := by
      have : |s| ≤ η := hsη.trans (by simpa using mul_le_mul_of_nonneg_left hr1 hη0)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hεa : a * ε ≤ a * (κ * |s| / 2) := mul_le_mul_of_nonneg_left hεs ha.le
    have htot : a * (hi' - lo') ≤ a * ℓmax := by
      have h' : a * (hi' - lo') ≤
          a * (|wordMap f (u ++ c) hi - wordMap f (u ++ c) lo| + |s| + ε) :=
        mul_le_mul_of_nonneg_left hlen2 ha.le
      have hκs : κ * (D ^ 3 * |s|) ≤ 1 / 4 * (D ^ 3 * |s|) :=
        mul_le_mul_of_nonneg_right hκ1 (by positivity)
      have hκs' : κ * (a * |s|) ≤ 1 / 4 * (a * |s|) :=
        mul_le_mul_of_nonneg_right hκ1 (by positivity)
      have hDs : 0 ≤ D ^ 3 * |s| := by positivity
      linarith
    exact le_of_mul_le_mul_left htot ha

end SmoothDimensionDrop.NearIdentityChains
