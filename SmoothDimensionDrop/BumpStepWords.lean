module

public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-!
# Word maps of systems of injective contractions of the unit interval

General facts used in the bump construction of Section 3.1: word maps of a system of
injective `c`-Lipschitz maps of `I`, their fixed points, their dependence on the generators,
and evaluation of a word from the innermost letter.
-/

namespace SmoothDimensionDrop.BumpStepWords

open Set IntervalGeometry

variable {κ : Type*}

/-- A system of maps of `I` into itself that are injective and `c`-Lipschitz on `I`, with
`0 ≤ c < 1`. -/
structure NiceSys (F : κ → ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  lt_one : c < 1
  mapsTo : ∀ i, MapsTo (F i) I I
  injOn : ∀ i, InjOn (F i) I
  lip : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |F i x - F i y| ≤ c * |x - y|

namespace NiceSys

variable {F : κ → ℝ → ℝ} {c : ℝ}

theorem word_injOn (hF : NiceSys F c) (h : List κ) : InjOn (wordMap F h) I := by
  induction h with
  | nil => exact injOn_id _
  | cons i h ih => exact (hF.injOn i).comp ih (mapsTo_wordMap hF.mapsTo h)

theorem word_lip_one (hF : NiceSys F c) (h : List κ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap F h x - wordMap F h y| ≤ |x - y| :=
  (abs_sub_le_pow_mul hF.mapsTo hF.lip h hx hy).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hF.nonneg hF.lt_one.le))

/-- A nonempty word has at most one fixed point in `I`. -/
theorem word_fixed_unique (hF : NiceSys F c) {h : List κ} (hh : h ≠ []) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hfx : wordMap F h x = x) (hfy : wordMap F h y = y) : x = y := by
  have h1 := abs_sub_le_pow_mul hF.mapsTo hF.lip h hx hy
  rw [hfx, hfy] at h1
  have := pow_lt_one₀ hF.nonneg hF.lt_one (List.length_pos_iff.2 hh).ne'
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (by nlinarith [abs_nonneg (x - y)]))

/-- If the generators of a second system of self-maps of `I` are uniformly `(1 - c) ε`-close
on `I`, all word maps are uniformly `ε`-close on `I`. -/
theorem word_close (hF : NiceSys F c) {G : κ → ℝ → ℝ} (hG : ∀ i, MapsTo (G i) I I) {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ∀ i, ∀ z ∈ I, |G i z - F i z| ≤ (1 - c) * ε) (h : List κ) {x : ℝ}
    (hx : x ∈ I) : |wordMap G h x - wordMap F h x| ≤ ε := by
  induction h with
  | nil => simpa using hε
  | cons i h ih =>
    have hgx := mapsTo_wordMap hG h hx
    calc |G i (wordMap G h x) - F i (wordMap F h x)|
        ≤ |G i (wordMap G h x) - F i (wordMap G h x)| +
            |F i (wordMap G h x) - F i (wordMap F h x)| := abs_sub_le _ _ _
      _ ≤ (1 - c) * ε + c * ε := add_le_add (hclose i _ hgx)
          ((hF.lip i _ hgx _ (mapsTo_wordMap hF.mapsTo h hx)).trans
            (mul_le_mul_of_nonneg_left ih hF.nonneg))
      _ = ε := by ring

end NiceSys

/-- Evaluation of a word from the innermost letter: if two systems agree at every input of
every letter along the evaluation, the values of the word agree. -/
theorem wordMap_congr_of_splits {F G : κ → ℝ → ℝ} {x : ℝ} {w : List κ}
    (h : ∀ s c t, w = s ++ c :: t → G c (wordMap F t x) = F c (wordMap F t x)) :
    wordMap G w x = wordMap F w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show G i (wordMap G w x) = F i (wordMap F w x)
    rw [ih fun s c t hst => h (i :: s) c t (by simp [hst])]
    exact h [] i w rfl

end SmoothDimensionDrop.BumpStepWords
