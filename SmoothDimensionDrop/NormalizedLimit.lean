module

public import SmoothDimensionDrop.IndexedCopies
public import SmoothDimensionDrop.SmoothRounds
public import SmoothDimensionDrop.RetainedRound

@[expose] public section

namespace SmoothDimensionDrop.NormalizedLimit

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal ContDiff
open CoordinateTransport BlockGeometry IndexedCopies

/-- The output of the normalized construction at tolerance `η`: smooth branches `G` of `I`
with nonvanishing derivatives bounded by `η` in the uniform and the Hölder norm, such that
the extended system has an attractor without exact overlaps, of Hausdorff dimension `t` and
zero `t`-dimensional Hausdorff measure, on which the derivative weights of `G` sum to `1-ρ`. -/
def NormalizedExtension {ι : Type*} (F : ι → ℝ → ℝ) (α t T ρ η : ℝ) : Prop :=
  ∃ (M : ℕ) (G : Fin M → ℝ → ℝ) (K : Set ℝ),
    (∀ j, MapsTo (G j) I I) ∧ (∀ j x, x ∈ I → derivWithin (G j) I x ≠ 0) ∧
    (∀ j, ContDiffOn ℝ ∞ (G j) I) ∧ (∀ j, DerivativeBounds α (G j) η η) ∧
    IsAttractor (Sum.elim F G) K ∧ ¬ HasExactOverlap (Sum.elim F G) K ∧
    dimH K = ENNReal.ofReal t ∧ Measure.hausdorffMeasure t K = 0 ∧
    ∀ x ∈ K, (∑ j, |derivWithin (G j) I x| ^ T) = 1-ρ

/-- Turn the selected finite models into one smooth extension. Finite-stage
pressure is used only through the cover and derivative certificates. -/
theorem of_rounds {O C : Type*} [Fintype O] [Nonempty O] [Fintype C]
    {F : O → ℝ → ℝ} {α t T ρ η a r p : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ht : 0 ≤ t) (hr : 0 < r)
    (hf : ∀ i, RegularBranch α (F i))
    (hwgt : ρ + (Fintype.card (Option C) : ℝ)*r^T = 1)
    (G : ℕ → Option C → ℝ → ℝ) (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hhalf : ∀ n, d (n+1) ≤ d n/2) (hsmall : 2*d 0 < r) (hcont : r+2*d 0 < 1)
    (hη : |a-p|+r+2*d 0 ≤ η) (hinit : ∀ i, G 0 i = fun x => r*x+a)
    (hs : ∀ n i, ContDiff ℝ ∞ (G n i))
    (hinc : ∀ n i k, k ≤ n+2 → ∀ x, |iteratedDeriv k (fun y => G (n+1) i y-G n i y) x| ≤ d n)
    (hm : ∀ n i, MapsTo (G n i) I I)
    (S : ℕ → Set ℝ) (hS : ∀ n, IsAttractor (combine F (G n)) (S n))
    (hflat : ∀ n i x, x ∈ S n → derivWithin (G n i) I x = r)
    (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 t)) (W : ℕ → List (Letter O C) × List (Letter O C))
    (hW : Function.Surjective W)
    (cert : ∀ n, RetainedRound.Certificate (combine F (G (n+1))) α t (v n) ((1/2:ℝ)^n) (W n).1 (W n).2)
    (hretain : ∀ n, 2*d (n+1) ≤ (cert n).radius) :
    NormalizedExtension F α t T ρ η := by
  classical
  choose g hgs hval hder hnear hD hH using fun i => SmoothRounds.controlled_limit
    (fun n => hs n i) hα₁ (hinit i) hd hhalf (fun n => hinc n i)
  have gmaps (i : Option C) : MapsTo (g i) I I := fun x hx =>
    isClosed_Icc.mem_of_tendsto (hval i x) (Eventually.of_forall fun n => hm n i hx)
  have gd (i : Option C) (x : ℝ) (hx : x ∈ I) : |derivWithin (g i) I x-r| ≤ 2*d 0 :=
    le_of_tendsto ((hder i x hx).sub_const r).abs (Eventually.of_forall fun n => hD i n x hx)
  have gnonzero (i : Option C) (x : ℝ) (hx : x ∈ I) : derivWithin (g i) I x ≠ 0 :=
    ne_of_gt (by linarith [(abs_le.mp (gd i x hx)).1])
  have db (i : Option C) : DerivativeBounds α (g i) (r+2*d 0) (2*d 0) := by
    refine ⟨((hgs i).of_le (by simp)).contDiffOn,by linarith [hd 0],by linarith [hd 0],?_,?_⟩
    · intro x hx
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (gd i x hx)).1],by linarith [(abs_le.mp (gd i x hx)).2]⟩
    · intro x hx y hy
      exact le_of_tendsto (((hder i x hx).sub (hder i y hy)).abs)
        (Eventually.of_forall fun n => hH i n x hx y hy)
  have hreg (i : Letter O C) : RegularBranch α (combine F g i) := by
    cases i with
    | old j => exact hf j
    | reset => exact (db none).regular (gmaps _) (gnonzero _) hcont
    | tag j => exact (db (some j)).regular (gmaps _) (gnonzero _) hcont
  let : Nonempty (Letter O C) := ⟨.reset⟩
  obtain ⟨K,hK⟩ := ExtensionGeometry.exists_attractor hreg
  have near (n : ℕ) : Stages.Within (combine F g) (combine F (G n)) (2*d n) := by
    rintro (i|_|c) x hx
    · simp [combine,hd n]
    · exact hnear none n x hx
    · exact hnear (some c) n x hx
  have hc (n : ℕ) := (cert n).persists _ K hreg hK (fun i x hx =>
      ⟨((near (n+1) i x hx).1.trans (hretain n)),((near (n+1) i x hx).2.trans (hretain n))⟩)
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hμ := Limit.measure_zero_of_covers (fun n => (cert n).cover) hz hz
    (fun n => (cert n).diam) (fun n => (hc n).1) (fun n => (cert n).cost)
  have hDim := Limit.dimension_of_lower_bounds ht hμ hv (fun n => (hc n).2.1)
  have hfree : ¬ HasExactOverlap (combine F g) K := by
    apply Limit.no_overlap_of_witnesses (Subset.rfl : K ⊆ K)
    intro u w huw
    obtain ⟨n,hn⟩ := hW (u,w)
    simpa only [hn] using (hc n).2.2
      (show (W n).1 ≠ (W n).2 by simpa only [hn] using huw)
  obtain ⟨_,b,_,_,hb,hb₁,_,hLip,_,_⟩ := IntervalGeometry.generator_bounds hf
  let B := max b (r+2*d 0)
  have hB : 0 ≤ B := hb.trans (le_max_left ..)
  have hB₁ : B < 1 := max_lt hb₁ hcont
  have hlip (n : ℕ) (i : Letter O C) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      dist (combine F (G n) i x) (combine F (G n) i y) ≤ B * dist x y := by
    rw [Real.dist_eq,Real.dist_eq]
    have hcopy (j : Option C) : |G n j x-G n j y| ≤ B*|x-y| := by
      obtain ⟨z,hz,he⟩ := IntervalGeometry.secant (g := G n j) ((hs n j).contDiffOn.of_le (by simp)) hx hy
      rw [he]
      have hh := abs_le.mp (hD j n z hz)
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩ : |derivWithin (G n j) I z| ≤ r+2*d 0).trans (le_max_right ..)
    cases i with
    | old j =>
      exact (IntervalGeometry.lip_bound (hf j).2.1 hx hy).trans (mul_le_mul_of_nonneg_right ((hLip j).trans (le_max_left ..)) (abs_nonneg _))
    | reset => exact hcopy _
    | tag j => exact hcopy _
  have hdlim : Tendsto (fun n => 2*d n) atTop (𝓝 0) := by
    simpa using ((RoundInduction.summable_budgets hd hhalf).tendsto_atTop_zero.const_mul 2)
  have hflat' (j : Option C) (x : ℝ) (hx : x ∈ K) : derivWithin (g j) I x = r := by
    let i : Letter O C := j.elim .reset .tag
    have hi (G' : Option C → ℝ → ℝ) : combine F G' i = G' j := by cases j <;> rfl
    have H := PerturbationLimit.derivative_on_limit hK hS hB hB₁ hα hdlim hlip
      (fun n i x hx => by simpa only [Real.dist_eq] using (near n i x hx).1) i r
      (fun x hx => by simpa only [hi] using hder j x hx)
      (B := 2*d 0) (fun n x hx y hy => by simpa only [hi,Real.dist_eq] using hH j n x hx y hy)
      (fun n y hy => by simpa only [hi] using hflat n j y hy) x hx
    simpa only [hi] using H
  let M := Fintype.card (Option C)
  let e : Fin M ≃ Option C := (Fintype.equivFin _).symm
  let E : (O ⊕ Fin M) ≃ Letter O C := (Equiv.sumCongr (Equiv.refl O) e).trans (fullEquiv O C).symm
  have he (i : O ⊕ Fin M) : Sum.elim F (fun j => g (e j)) i = combine F g (E i) := by
    cases i with
    | inl i => rfl
    | inr i => change g (e i) = combine F g ((fullEquiv O C).symm (.inr (e i))); cases e i <;> rfl
  obtain ⟨hK',hfree'⟩ := relabel E he hK
  refine ⟨M,fun j => g (e j),K,fun j => gmaps _,fun j => gnonzero _,
    fun j => (hgs _).contDiffOn,fun j => (db _).weaken (by linarith [abs_nonneg (a-p)])
    (by linarith [abs_nonneg (a-p)]),hK',hfree' hfree,hDim,hμ,?_⟩
  intro x hx
  simp only [hflat' _ x hx,abs_of_pos hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [M]; linarith

end SmoothDimensionDrop.NormalizedLimit
