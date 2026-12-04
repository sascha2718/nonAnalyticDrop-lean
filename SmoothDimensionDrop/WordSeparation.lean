module

public import SmoothDimensionDrop.BlockGeometry
public import SmoothDimensionDrop.DimensionStability

@[expose] public section

namespace SmoothDimensionDrop.WordSeparation

open Set Topology Filter
open BlockGeometry TranslationEnergy

variable {ι : Type*} {f : ι → ℝ → ℝ}

/-- A witness can avoid the fixed points of every nonempty word at once.
In particular it can be marked before imposing any finite return time. -/
theorem witness_input [Fintype ι] [Nonempty ι] (hf : ∀ i, RegularBranch 1 (f i))
    {S : Set ℝ} (hSI : S ⊆ I) (hS : ¬ S.Countable) (w : List ι) :
    ∃ x ∈ S, ∀ v : List ι, v ≠ [] → wordMap f v (wordMap f w x) ≠ wordMap f w x := by
  let B := ⋃ v : {v : List ι // v ≠ []}, {y ∈ I | wordMap f v.1 y = y}
  obtain ⟨_,b,_,hb,hb₁,hLip,_⟩ := IntervalGeometry.generator_bounds fun i => (hf i).c1Branch
  have hB : B.Countable := countable_iUnion fun v => Set.Subsingleton.countable
    fun x ⟨hx,hxx⟩ y ⟨hy,hyy⟩ => abs_sub_nonpos.mp (by
      have h := IntervalGeometry.word_distance hf hLip v.1 hx hy
      rw [hxx,hyy] at h
      nlinarith [abs_nonneg (x-y),pow_lt_one₀ hb hb₁ (List.length_pos_iff.mpr v.2).ne'])
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := not_subset.mp fun H =>
    hS ((mapsTo_image _ _).countable_of_injOn ((IntervalGeometry.word_injOn hf w).mono hSI)
      (hB.mono H))
  exact ⟨x,hx,fun v hv he =>
    hy (mem_iUnion.mpr ⟨⟨v,hv⟩,IntervalGeometry.word_mapsTo hf w (hSI hx),he⟩)⟩

/-- Separation of two words on a compact attractor is open. A sufficiently small
cylinder around a witness still contains a point of every nearby attractor. -/
theorem attractor_inequality_persists [Fintype ι] [Nonempty ι]
    (hf : ∀ i, RegularBranch 1 (f i)) {K : Set ℝ} (hK : IsAttractor f K) {u v : List ι}
    (hsep : u ≠ v → ∃ x ∈ K, wordMap f u x ≠ wordMap f v x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g L, (∀ i, RegularBranch 1 (g i)) → IsAttractor g L →
      DimensionStability.Within g f δ → u ≠ v → ∃ y ∈ L, wordMap g u y ≠ wordMap g v y := by
  by_cases huv : u = v
  · exact ⟨1,one_pos,fun _ _ _ _ _ h => (h huv).elim⟩
  obtain ⟨x,hx,hne⟩ := hsep huv
  let ε := |wordMap f u x - wordMap f v x| / 8
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨_,_,hc⟩ := IntervalGeometry.small_cylinders one_pos hf hK
  obtain ⟨w,hw,_⟩ :=
    hc x hx (min ε (1/2)) (lt_min hε (by norm_num)) ((min_le_right ..).trans_lt (by norm_num))
  obtain ⟨d,hd,hu⟩ := DimensionStability.word_continuous hf (u++w) hε
  obtain ⟨e,he,hv⟩ := DimensionStability.word_continuous hf (v++w) hε
  obtain ⟨_,b,_,hb,hb₁,hLip,_⟩ := IntervalGeometry.generator_bounds fun i => (hf i).c1Branch
  refine ⟨min d e,lt_min hd he,?_⟩
  intro g L hg hL hgf _
  obtain ⟨z,hz⟩ := hL.nonempty
  have hzI := hL.subset_I hz
  refine ⟨_,hL.wordMap_mem w hz,?_⟩
  have hnear : |wordMap f w z - x| ≤ ε := (hw hzI).trans (min_le_left ..)
  have hdist (q : List ι) : |wordMap f q (wordMap f w z) - wordMap f q x| ≤ ε :=
    (IntervalGeometry.word_distance hf hLip q (IntervalGeometry.word_mapsTo hf w hzI)
      (hK.subset_I hx)).trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb₁.le)
        (abs_nonneg _)).trans (by simpa using hnear))
  have h₁ := (hu g hg (DimensionStability.within_mono hgf (min_le_left ..)) z hzI).1
  have h₂ := (hv g hg (DimensionStability.within_mono hgf (min_le_right ..)) z hzI).1
  simp only [wordMap_append,Function.comp_apply] at h₁ h₂
  intro heq
  rw [heq] at h₁
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁; obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
  obtain ⟨h₃,h₃'⟩ := abs_le.mp (hdist u); obtain ⟨h₄,h₄'⟩ := abs_le.mp (hdist v)
  have hbad : |wordMap f u x - wordMap f v x| ≤ 4*ε := abs_le.mpr ⟨by linarith,by linarith⟩
  dsimp [ε] at hε hbad
  linarith

/-- Two effective finite words with distinct affine first labels differ at
some parameter arbitrarily close to the frozen coefficients. Moving the
coordinate of the first label alone changes their difference at a positive
rate when `r < 1/3`. -/
theorem tagged_dense {E : Type*} {r b : ℝ} (hr : 0 ≤ r)
    (hr₃ : r < 1/3) (hb : b < 1) (z₀ : E → ℝ)
    (hc : ∀ᶠ z in 𝓝 z₀, Contracts (branch r z) b)
    (e : E) (a : Letter E) (ha : a = .reset ∨ ∃ j ≠ e, a = .tag j)
    (w v : List (Letter E)) {x : ℝ} (hx : x ∈ I) {U : Set (E → ℝ)} (hU : U ∈ 𝓝 z₀) :
    ∃ z ∈ U, wordMap (branch r z) (.tag e :: w) x ≠ wordMap (branch r z) (a :: v) x := by
  classical
  have ht : Tendsto (Function.update z₀ e) (𝓝 (z₀ e)) (𝓝 z₀) :=
    (continuous_const.update e continuous_id).tendsto' _ _ (by simp)
  obtain ⟨s,hs,hs',hs''⟩ :=
    ((frequently_gt_nhds (z₀ e)).and_eventually (ht (inter_mem hU hc))).exists
  have h0 : Contracts (branch r z₀) b := hc.self_of_nhds
  have htail (q : List (Letter E)) : wordMap (branch r z₀) q x ∈ I ∧
      wordMap (branch r (Function.update z₀ e s)) q x ∈ I ∧ TailBound r (z₀ e) s
        (wordMap (branch r z₀) q x) (wordMap (branch r (Function.update z₀ e s)) q x) := by
    induction q with
    | nil =>
      refine ⟨hx, hx, ?_⟩
      simpa [TailBound, wordMap] using div_nonneg (abs_nonneg (s - z₀ e)) (by linarith : 0 ≤ 1 - r)
    | cons a q ih =>
      obtain ⟨h1,h2,h3⟩ := ih
      refine ⟨h0.maps a h1, hs''.maps a h2, ?_⟩
      have hk : r*|wordMap (branch r (Function.update z₀ e s)) q x -
          wordMap (branch r z₀) q x| + |s-z₀ e| ≤ |s-z₀ e|/(1-r) :=
        (add_le_add_left (mul_le_mul_of_nonneg_left h3 hr) _).trans_eq
          (by field_simp [(by linarith : 1 - r ≠ 0)]; ring)
      rcases a with _|_|j
      · exact (h0.bound .old _ h2 _ h1).trans
          ((mul_le_of_le_one_left (abs_nonneg _) hb.le).trans h3)
      · exact (affine_step (a' := 1/6) (a := 1/6) hr (by simp)).trans hk
      · have hj : |(1/6+Function.update z₀ e s j)-(1/6+z₀ j)| ≤ |s-z₀ e| := by
          by_cases hj : j = e <;> simp [hj]
        simpa [TailBound, wordMap, branch, ← add_assoc] using (affine_step hr hj).trans hk
  have hpos : 0 < (1-2*r/(1-r))*(s-z₀ e) :=
    mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))) (sub_pos.mpr hs)
  by_contra! H
  have h2 := H z₀ (mem_of_mem_nhds hU)
  have h3 := H _ hs'
  rcases ha with rfl | ⟨j,hj,rfl⟩
  · have hh := firstDiscrepancy_slope (a := 1/6) (b := 1/6) hr hs.le (htail w).2.2 (htail v).2.2
    simp [wordMap,branch] at hh h2 h3
    linarith
  · have hh := firstDiscrepancy_slope (a := 1/6) (b := 1/6+z₀ j) hr hs.le (htail w).2.2
      (htail v).2.2
    simp [wordMap,branch,hj] at hh h2 h3
    linarith

end SmoothDimensionDrop.WordSeparation
