module

public import SmoothDimensionDrop.BumpStepUniform

@[expose] public section

/-!
# Stability of separations and non-return conditions

Stability of the bump step: below the threshold, a separation of two words at a
point and finitely many non-return conditions for a compact set persist under uniformly
small changes of the perturbation.
-/

namespace SmoothDimensionDrop.BumpStepStab

open Set Filter Topology BumpStepWords BumpStepUniform Bumps

variable {ι : Type*} {α : ℝ} {f : ι → ℝ → ℝ} {v : List ι} {K' : Set ℝ} {m : ℕ}
  {δs c' : ℝ} {V : Set ℝ}

/-- Uniformly `e`-close perturbations give uniformly `e`-close generators. -/
theorem ext_close {b b' : Fin m → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ j y, |b' j y - b j y| ≤ e) (i : ι ⊕ Fin m) (z : ℝ) :
    |ext f v b' i z - ext f v b i z| ≤ e := by
  cases i with
  | inl i => simpa using he
  | inr j => simpa using h j z

/-- Stability below the threshold. -/
theorem stab [Fintype ι] (hS : Setup α f v K' m δs c' V) : StabProperty f v m δs := by
  intro b' U x u w N hb' hU hUsub hx hne hdisj
  have hn' := hS.nice b' hb'
  have h1c : 0 < 1 - c' := sub_pos.2 hn'.lt_one
  set F' := ext f v b' with hF'
  set d₀ := |wordMap F' u x - wordMap F' w x| with hd₀
  have hd0 : 0 < d₀ := abs_pos.2 (sub_ne_zero.2 hne)
  have hUI : U ⊆ I := hUsub.trans Ioo_subset_Icc_self
  have hH : {h : List (ι ⊕ Fin m) | h.length < N}.Finite := List.finite_length_lt _ N
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * (e / (1 - c')) < d₀ ∧
      ∀ h ∈ {h : List (ι ⊕ Fin m) | h.length < N}, h ≠ [] → ∀ y ∈ U, ∀ z ∈ U,
        e / (1 - c') < |wordMap F' h y - z| := by
    refine Eventually.and ?_ ((hH.eventually_all).2 fun h hh => ?_)
    · filter_upwards [eventually_lt (by positivity : 0 < d₀ * (1 - c') / 2)] with e he
      have : e / (1 - c') < d₀ / 2 := by
        rw [div_lt_iff₀ h1c]
        linarith [show d₀ / 2 * (1 - c') = d₀ * (1 - c') / 2 by ring]
      linarith
    · by_cases hh0 : h = []
      · exact Eventually.of_forall fun e h' => absurd hh0 h'
      · have hcpt : IsCompact (wordMap F' h '' U) :=
          hU.image_of_continuousOn ((hn'.word_continuousOn h).mono hUI)
        obtain ⟨d, hd, hdist⟩ := exists_pos_le_abs_sub hcpt hU (hdisj h hh0 hh)
        filter_upwards [eventually_lt (mul_pos hd h1c)] with e he
        intro _ y hy z hz
        have := hdist _ (mem_image_of_mem _ hy) z hz
        rw [div_lt_iff₀ h1c]
        nlinarith
  obtain ⟨e, he, he1, he2⟩ := exists_pos_of_eventually hev
  refine ⟨e, he, fun b'' hb'' hclose => ?_⟩
  have hcl (g : List (ι ⊕ Fin m)) (y : ℝ) (hy : y ∈ I) :
      |wordMap (ext f v b'') g y - wordMap F' g y| ≤ e / (1 - c') :=
    hn'.word_close (hS.nice b'' hb'').mapsTo he.le (fun i z _ => ext_close he.le hclose i z) g hy
  refine ⟨fun heq => ?_, fun h hh0 hh => ?_⟩
  · have h1 := hcl u x hx
    have h2 := hcl w x hx
    rw [heq, abs_sub_comm] at h1
    have h3 := abs_sub_le (wordMap F' u x) (wordMap (ext f v b'') w x) (wordMap F' w x)
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyU
    have h1 := he2 h hh hh0 y hy _ hyU
    have h2 := hcl h y (hUI hy)
    rw [abs_sub_comm] at h2
    linarith

end SmoothDimensionDrop.BumpStepStab
