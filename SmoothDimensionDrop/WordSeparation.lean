module

public import SmoothDimensionDrop.BlockGeometry
public import SmoothDimensionDrop.DimensionStability
public import SmoothDimensionDrop.Words
public import SmoothDimensionDrop.Bump
public import SmoothDimensionDrop.Attractor

@[expose] public section

namespace SmoothDimensionDrop.WordSeparation

open Set Topology Filter
open BlockGeometry TranslationEnergy

variable {ι : Type*} {f : ι → ℝ → ℝ} {α : ℝ}

theorem word_injective (hf : ∀ i, RegularBranch α (f i)) (w : List ι) : InjOn (wordMap f w) I := by
  have hi (i : ι) : InjOn (f i) I := by
    intro x hx y hy he
    obtain ⟨c,hc,H⟩ := IntervalGeometry.secant (hf i).2.1 hx hy
    rw [he,sub_self,abs_zero] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (abs_ne_zero.mpr ((hf i).2.2.1 c hc))))
  induction w with
  | nil => exact injOn_id I
  | cons i w ih => exact (hi i).comp ih (IntervalGeometry.word_mapsTo hf w)

theorem fixed_points_subsingleton [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    (w : List ι) (hw : w ≠ []) : {x ∈ I | wordMap f w x = x}.Subsingleton := by
  obtain ⟨_,b,_,_,hb,hb₁,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  rintro x ⟨hx,hxx⟩ y ⟨hy,hyy⟩
  have h := IntervalGeometry.word_distance hf hb hLip w hx hy
  rw [hxx,hyy] at h
  by_contra he
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  have hstrict := pow_lt_one₀ hb hb₁ (List.length_pos_iff.mpr hw).ne'
  nlinarith [mul_pos (sub_pos.mpr hstrict) hp]

/-- A witness can avoid the fixed points of every nonempty word at once.
In particular it can be marked before imposing any finite return time. -/
theorem witness_input [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch α (f i))
    {S : Set ℝ} (hSI : S ⊆ I) (hS : ¬ S.Countable) (w : List ι) :
    ∃ x ∈ S, ∀ v : List ι, v ≠ [] → wordMap f v (wordMap f w x) ≠ wordMap f w x := by
  let B := ⋃ v : {v : List ι // v ≠ []}, {y ∈ I | wordMap f v.1 y = y}
  have hB : B.Countable := countable_iUnion fun v => (fixed_points_subsingleton hf v v.2).countable
  have hu : ¬ (wordMap f w '' S).Countable := fun h =>
    hS ((mapsTo_image _ _).countable_of_injOn ((word_injective hf w).mono hSI) h)
  have hex : ∃ y ∈ wordMap f w '' S, y ∉ B := by
    by_contra! H
    exact hu (hB.mono H)
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := hex
  exact ⟨x,hx,fun v hv he => hy (mem_iUnion.mpr ⟨⟨v,hv⟩,IntervalGeometry.word_mapsTo hf w (hSI hx),he⟩)⟩

/-- Separation on a compact attractor is open. A sufficiently small cylinder
around the witness still contains a point of every nearby attractor. -/
theorem attractor_inequality_persists [Fintype ι] [Nonempty ι] (hα : 0 < α)
    (hf : ∀ i, RegularBranch α (f i)) {K : Set ℝ} (hK : IsAttractor f K)
    {u v : List ι} {x : ℝ} (hx : x ∈ K) (hne : wordMap f u x ≠ wordMap f v x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ι → ℝ → ℝ, (∀ i, RegularBranch α (g i)) → Stages.Within g f δ →
      ∀ L, IsAttractor g L → ∃ y ∈ L, wordMap g u y ≠ wordMap g v y := by
  let ε := |wordMap f u x - wordMap f v x| / 8
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨_,_,hc⟩ := IntervalGeometry.small_cylinders hα hf hK
  obtain ⟨w,hw,_⟩ := hc x hx (min ε (1/2)) (lt_min hε (by norm_num)) ((min_le_right ..).trans_lt (by norm_num))
  obtain ⟨d,hd,hu⟩ := DimensionStability.word_continuous hf (u++w) hε
  obtain ⟨e,he,hv⟩ := DimensionStability.word_continuous hf (v++w) hε
  obtain ⟨_,b,_,_,hb,hb₁,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  refine ⟨min d e,lt_min hd he,?_⟩
  intro g hg hgf L hL
  obtain ⟨z,hz⟩ := hL.nonempty
  have hzI := hL.subset_I hz
  refine ⟨_,hL.wordMap_mem w hz,?_⟩
  have hnear : |wordMap f w z - x| ≤ ε := by
    simpa only [Metric.mem_closedBall,Real.dist_eq] using (show dist (wordMap f w z) x ≤ ε from
      (hw hzI : dist (wordMap f w z) x ≤ min ε (1/2)).trans (min_le_left ..))
  have hdist (q : List ι) : |wordMap f q (wordMap f w z) - wordMap f q x| ≤ ε :=
    (IntervalGeometry.word_distance hf hb hLip q (IntervalGeometry.word_mapsTo hf w hzI)
      (hK.subset_I hx)).trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb₁.le)
        (abs_nonneg _)).trans (by simpa using hnear))
  have h₁ := (hu g hg (fun i y hy => ⟨(hgf i y hy).1.trans (min_le_left ..),
    (hgf i y hy).2.trans (min_le_left ..)⟩) z hzI).1
  have h₂ := (hv g hg (fun i y hy => ⟨(hgf i y hy).1.trans (min_le_right ..),
    (hgf i y hy).2.trans (min_le_right ..)⟩) z hzI).1
  simp only [wordMap_append,Function.comp_apply] at h₁ h₂
  intro heq
  rw [heq] at h₁
  have h₃ := hdist u
  have h₄ := hdist v
  apply abs_le.mp at h₁; apply abs_le.mp at h₂
  apply abs_le.mp at h₃; apply abs_le.mp at h₄
  have hbad : |wordMap f u x - wordMap f v x| ≤ 4*ε := abs_le.mpr ⟨by linarith [h₁.1,h₂.2,h₃.2,h₄.1],
    by linarith [h₁.2,h₂.1,h₃.1,h₄.2]⟩
  dsimp [ε] at hε hbad
  linarith

private theorem foldr_word {A : Type*} (G : A → ℝ → ℝ) (w : List A) (x : ℝ) :
    w.foldr G x = wordMap G w x := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Change just one translation coordinate and evaluate a finite effective suffix
at a fixed point of the retained subsystem. -/
theorem tail_at_witness {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hb : b < 1) {z z' : E → ℝ} (e : E) (hcoord : ∀ i, i ≠ e → z i = z' i)
    (h0 : Contracts (branch F r d z) b) (h1 : Contracts (branch F r d z') b)
    (w : List (Letter O E)) {x : ℝ} (hx : x ∈ I) :
    TailBound r (z e) (z' e) (wordMap (branch F r d z) w x) (wordMap (branch F r d z') w x) := by
  classical
  let G := fun a t => branch F r d (Function.update z e t) a
  have hsame : Function.update z e (z e) = z := by funext j; by_cases hj : j = e <;> simp [hj]
  have hnew : Function.update z e (z' e) = z' := by
    funext j; by_cases hj : j = e
    · simp [hj]
    · simp [hj,hcoord j hj]
  have hm (a : Letter O E) (q : ℝ) (hq : q = z e ∨ q = z' e) : MapsTo (G a q) I I := by
    rcases hq with rfl|rfl
    · simpa [G,hsame] using h0.maps a
    · simpa [G,hnew] using h1.maps a
  have hstep (a : Letter O E) (p : ℝ) (hp : p ∈ I) (q : ℝ) (hq : q ∈ I) :
      |G a (z' e) q - G a (z e) p| ≤ |q-p| ∨ |G a (z' e) q - G a (z e) p| ≤ r*|q-p| + |z' e-z e| := by
    simp only [G,hsame,hnew]
    cases a with
    | old i => exact Or.inl ((h0.bound (.old i) q hq p hp).trans ((mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)).trans_eq (one_mul _)))
    | reset => exact Or.inr (by simpa [branch] using (affine_step (a' := d) (a := d) hr (by simp) (x := p) (y := q)))
    | tag j =>
      refine Or.inr ?_
      have hdiff : |(d+z' j)-(d+z j)| ≤ |z' e-z e| := by
        by_cases hj : j = e
        · simp [hj]
        · simp [hcoord _ hj]
      simpa [branch,← add_assoc] using (affine_step (x := p) (y := q) hr hdiff)
  simpa [G,hsame,hnew,foldr_word] using tailBound_word G I hr hr₁ hm hstep w hx

/-- Equality of these finite evaluations can hold for at most one value on
each coordinate line. The slope is strictly positive when r < 1/3. -/
theorem tagged_pair {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ} (hr : 0 ≤ r) (hr₃ : r < 1/3)
    (hb : b < 1) {z z' : E → ℝ} (e : E) (hcoord : ∀ i, i ≠ e → z i = z' i)
    (h0 : Contracts (branch F r d z) b) (h1 : Contracts (branch F r d z') b)
    (he : z e < z' e) (a : Letter O E) (ha : a = .reset ∨ ∃ j ≠ e, a = .tag j)
    (w v : List (Letter O E)) {x : ℝ} (hx : x ∈ I) :
    wordMap (branch F r d z) (.tag e :: w) x ≠ wordMap (branch F r d z) (a :: v) x ∨
      wordMap (branch F r d z') (.tag e :: w) x ≠ wordMap (branch F r d z') (a :: v) x := by
  have htail := fun (q : List (Letter O E)) => tail_at_witness F hr (by linarith) hb e hcoord h0 h1 q hx
  have hpos : 0 < (1-2*r/(1-r))*(z' e-z e) :=
    mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))) (sub_pos.mpr he)
  rcases ha with rfl | ⟨j,hj,rfl⟩
  · have hh := firstDiscrepancy_slope (a := d) (b := d) hr he.le (htail w) (htail v)
    by_contra! h
    obtain ⟨h2,h3⟩ := h
    simp only [wordMap] at hh
    change r*_+d+z e = r*_+d at h2
    change r*_+d+z' e = r*_+d at h3
    linarith
  · have hh := firstDiscrepancy_slope (a := d) (b := d+z j) hr he.le (htail w) (htail v)
    by_contra! H
    obtain ⟨h2,h3⟩ := H
    simp only [wordMap] at hh
    change r*_+d+z e = r*_+d+z j at h2
    change r*_+d+z' e = r*_+d+z' j at h3
    rw [← hcoord j hj] at h3
    linarith

end SmoothDimensionDrop.WordSeparation
