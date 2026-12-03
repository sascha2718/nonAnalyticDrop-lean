module

public import SmoothDimensionDrop.BumpDefs

@[expose] public section

/-!
# Word maps of systems of injective contractions of the unit interval

General facts used in the bump construction of Section 3.1: word maps of a system of
injective `c`-Lipschitz maps of `I`, their fixed points, their dependence on the generators,
evaluation of a word from the innermost letter, and positive distances between compact sets.
-/

namespace SmoothDimensionDrop.BumpStepWords

open Set Filter Topology

variable {κ : Type*}

/-- A system of maps of `I` into itself that map `(0,1)` into itself and are injective and
`c`-Lipschitz on `I`, with `0 ≤ c < 1`. -/
structure NiceSys (F : κ → ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  lt_one : c < 1
  mapsTo : ∀ i, MapsTo (F i) I I
  mapsTo_Ioo : ∀ i, MapsTo (F i) (Ioo 0 1) (Ioo 0 1)
  injOn : ∀ i, InjOn (F i) I
  lip : ∀ i, ∀ x ∈ I, ∀ y ∈ I, |F i x - F i y| ≤ c * |x - y|

/-- Words of a system of self-maps of a set are self-maps of that set. -/
theorem wordMap_mapsTo_of {F : κ → ℝ → ℝ} {V : Set ℝ} (hV : ∀ i, MapsTo (F i) V V)
    (h : List κ) : MapsTo (wordMap F h) V V := by
  induction h with
  | nil => exact mapsTo_id _
  | cons i h ih => exact (hV i).comp ih

namespace NiceSys

variable {F : κ → ℝ → ℝ} {c : ℝ}

theorem word_mapsTo (hF : NiceSys F c) (h : List κ) : MapsTo (wordMap F h) I I :=
  wordMap_mapsTo_of hF.mapsTo h

theorem word_mapsTo_Ioo (hF : NiceSys F c) (h : List κ) :
    MapsTo (wordMap F h) (Ioo 0 1) (Ioo 0 1) :=
  wordMap_mapsTo_of hF.mapsTo_Ioo h

theorem word_injOn (hF : NiceSys F c) (h : List κ) : InjOn (wordMap F h) I := by
  induction h with
  | nil => exact injOn_id _
  | cons i h ih => exact (hF.injOn i).comp ih (hF.word_mapsTo h)

theorem word_lip (hF : NiceSys F c) (h : List κ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap F h x - wordMap F h y| ≤ c ^ h.length * |x - y| := by
  induction h with
  | nil => simp
  | cons i h ih =>
    calc |F i (wordMap F h x) - F i (wordMap F h y)| ≤ c * |wordMap F h x - wordMap F h y| :=
          hF.lip i _ (hF.word_mapsTo h hx) _ (hF.word_mapsTo h hy)
      _ ≤ c * (c ^ h.length * |x - y|) := mul_le_mul_of_nonneg_left ih hF.nonneg
      _ = c ^ (i :: h).length * |x - y| := by rw [List.length_cons, pow_succ]; ring

theorem word_lip_one (hF : NiceSys F c) (h : List κ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |wordMap F h x - wordMap F h y| ≤ |x - y| :=
  (hF.word_lip h hx hy).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hF.nonneg hF.lt_one.le))

theorem word_continuousOn (hF : NiceSys F c) (h : List κ) : ContinuousOn (wordMap F h) I := by
  have hL : LipschitzOnWith 1 (wordMap F h) I := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa [Real.dist_eq] using hF.word_lip_one h hx hy
  exact hL.continuousOn

/-- A nonempty word has at most one fixed point in `I`. -/
theorem word_fixed_unique (hF : NiceSys F c) {h : List κ} (hh : h ≠ []) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hfx : wordMap F h x = x) (hfy : wordMap F h y = y) : x = y := by
  by_contra hxy
  have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have hc : c ^ h.length < 1 := pow_lt_one₀ hF.nonneg hF.lt_one (List.length_pos_iff.2 hh).ne'
  have h1 := hF.word_lip h hx hy
  rw [hfx, hfy] at h1
  exact (mul_lt_of_lt_one_left hpos hc).not_ge h1

/-- If the generators of a second system of self-maps of `I` are uniformly `ε`-close on `I`,
all word maps are uniformly `ε / (1 - c)`-close on `I`. -/
theorem word_close (hF : NiceSys F c) {G : κ → ℝ → ℝ} (hG : ∀ i, MapsTo (G i) I I) {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ∀ i, ∀ z ∈ I, |G i z - F i z| ≤ ε) (h : List κ) {x : ℝ}
    (hx : x ∈ I) : |wordMap G h x - wordMap F h x| ≤ ε / (1 - c) := by
  have h1c : 0 < 1 - c := sub_pos.2 hF.lt_one
  induction h with
  | nil => simpa using div_nonneg hε h1c.le
  | cons i h ih =>
    have hgx := wordMap_mapsTo_of hG h hx
    have hfx := hF.word_mapsTo h hx
    calc |G i (wordMap G h x) - F i (wordMap F h x)|
        ≤ |G i (wordMap G h x) - F i (wordMap G h x)| +
            |F i (wordMap G h x) - F i (wordMap F h x)| := abs_sub_le _ _ _
      _ ≤ ε + c * (ε / (1 - c)) := add_le_add (hclose i _ hgx)
          ((hF.lip i _ hgx _ hfx).trans (mul_le_mul_of_nonneg_left ih hF.nonneg))
      _ = ε / (1 - c) := by field_simp; ring

end NiceSys

/-- Evaluation of a word from the innermost letter: if two systems agree at every input of
every letter along the evaluation, the values of the word agree. -/
theorem wordMap_congr_of_splits {F G : κ → ℝ → ℝ} {x : ℝ} {w : List κ}
    (h : ∀ s c t, w = s ++ c :: t → G c (wordMap F t x) = F c (wordMap F t x)) :
    wordMap G w x = wordMap F w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ih' := ih fun s c t hst => h (i :: s) c t (by simp [hst])
    show G i (wordMap G w x) = F i (wordMap F w x)
    rw [ih']
    exact h [] i w rfl

/-- A continuous map of `I` that is injective on `I` and sends both endpoints into `I` maps
`I` and `(0,1)` into themselves. -/
theorem mapsTo_of_injOn {g : ℝ → ℝ} (hc : ContinuousOn g I) (hi : InjOn g I) (h0 : g 0 ∈ I)
    (h1 : g 1 ∈ I) : MapsTo g I I ∧ MapsTo g (Ioo 0 1) (Ioo 0 1) := by
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hi with hm | hm
  · refine ⟨fun x hx => ⟨h0.1.trans (hm.monotoneOn hz hx hx.1),
      (hm.monotoneOn hx ho hx.2).trans h1.2⟩, fun x hx => ?_⟩
    have hx' := Ioo_subset_Icc_self hx
    exact ⟨h0.1.trans_lt (hm hz hx' hx.1), (hm hx' ho hx.2).trans_le h1.2⟩
  · refine ⟨fun x hx => ⟨h1.1.trans (hm.antitoneOn hx ho hx.2),
      (hm.antitoneOn hz hx hx.1).trans h0.2⟩, fun x hx => ?_⟩
    have hx' := Ioo_subset_Icc_self hx
    exact ⟨h1.1.trans_lt (hm hx' ho hx.2), (hm hz hx' hx.1).trans_le h0.2⟩

/-- Two disjoint compact sets of the line are at positive distance. -/
theorem exists_pos_le_abs_sub {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) : ∃ d > 0, ∀ a ∈ A, ∀ b ∈ B, d ≤ |a - b| := by
  set D := (fun p : ℝ × ℝ => p.1 - p.2) '' (A ×ˢ B)
  have hD : IsCompact D := (hA.prod hB).image (continuous_fst.sub continuous_snd)
  have h0 : (0 : ℝ) ∉ D := by
    rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    have : a = b := sub_eq_zero.1 hab
    exact disjoint_left.1 hAB ha (this ▸ hb)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (hD.isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨d, hd, fun a ha b hb => ?_⟩
  by_contra hlt
  exact hball (by simpa [Real.dist_eq] using not_le.1 hlt) ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- A property that holds for all small positive reals holds for some positive real. -/
theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), p r) :
    ∃ r > 0, p r := by
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hr⟩

/-- Small positive reals lie below a given positive bound. -/
theorem eventually_lt {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < d :=
  (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds

end SmoothDimensionDrop.BumpStepWords
