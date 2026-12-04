module

public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.NormalizedLimit
public import SmoothDimensionDrop.RecordedCovers
public import SmoothDimensionDrop.RetainedRound

@[expose] public section

namespace SmoothDimensionDrop.DiagonalExtension

open MeasureTheory
open scoped ContDiff
open FiniteStage IndexedCopies BlockGeometry

/-- Iterated finite refinements of an initial stage whose copies have derivative `r` on `I`
converge to smooth copies `g` such that `combine g` is regular and has an attractor without
exact overlaps, of Hausdorff dimension `t` and zero `t`-dimensional Hausdorff measure, on
which every copy has derivative `r`. The radius retained at round `n` is chosen after its
cover, dimension estimate and word witness are known. -/
theorem of_refinement {C : Type*} [Fintype C] {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hr3 : r < 1/3) (base : Stage C t r)
    (hinit : ∀ i x, x ∈ I → derivWithin (copies base.model i) I x = r)
    (refine_one : Refinable C t r) :
    ∃ (g : Option C → ℝ → ℝ) (K : Set ℝ), (∀ i, RegularBranch 1 (combine g i)) ∧
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ IsAttractor (combine g) K ∧
      ¬ HasExactOverlap (combine g) K ∧ dimH K = ENNReal.ofReal t ∧
      Measure.hausdorffMeasure t K = 0 ∧ ∀ i, ∀ x ∈ K, derivWithin (g i) I x = r := by
  classical
  obtain ⟨v,-,hexp,hv⟩ := exists_seq_strictMono_tendsto' ht
  obtain ⟨W,hW⟩ := exists_surjective_nat (List (Letter C) × List (Letter C))
  let S := Stage C t r
  let Cert := fun n (s : S) => RetainedRound.Certificate (combine (copies s.model)) t (v n)
    ((1/2:ℝ)^n) (W n).1 (W n).2
  let radius : ℕ → S → ℝ := fun n s => match n with
    | 0 => r/2
    | j+1 => if h : Nonempty (Cert j s) then (Classical.choice h).radius else 1
  have hrpos (n : ℕ) (s : S) : 0 < radius n s := by
    rcases n with _ | j
    · exact half_pos hr
    · dsimp only [radius]; split_ifs with h; exacts [(Classical.choice h).positive,one_pos]
  let step := fun (n : ℕ) (s s' : S) (d : ℝ) => (∀ i l, l ≤ n+1 → ∀ x,
    |iteratedDeriv l (fun y => copies s'.model i y-copies s.model i y) x| ≤ d) ∧
    Nonempty (Cert n s')
  have next (n : ℕ) (s : S) (d : ℝ) (hd : 0 < d) : ∃ s', step n s s' d := by
    obtain ⟨s',hinc,hDim,hsep⟩ := refine_one s (v n) d (n+1) (W n).1 (W n).2
      (hexp n).1 (hexp n).2 hd
    obtain ⟨b,hb⟩ := s'.valid
    obtain ⟨p,hp,hlim⟩ := s'.negative
    obtain ⟨m,U,ho,hU,hcost⟩ := RecordedCovers.small_open_cover s'.model hb ht.le
      hr (by linarith) hp hlim
      (pow_pos (by norm_num : (0:ℝ)<1/2) n)
    refine ⟨s',hinc,?_⟩
    dsimp only [Cert]; rw [s'.raw]
    exact RetainedRound.certify s'.regular (s'.model.isAttractor hb) (hexp n).1 hDim _ _ hsep U
      ho hU hcost
  obtain ⟨ss,d,rfl,hpath⟩ := RoundInduction.choose_rounds base radius hrpos step next
  have h0 : 2*d 0 ≤ r/2 := (hpath 0).2.1
  obtain ⟨g,K,hreg,hgs,hK,near,hflat⟩ := NormalizedLimit.of_rounds (fun n => copies (ss n).model)
    d (fun n => (hpath n).1.le) (fun n => (hpath n).2.2.1) (by linarith) (by linarith) hinit
    (fun n => (ss n).smooth_copies) (fun n => (hpath n).2.2.2.1)
    (fun n i => by cases i; exacts [((ss n).regular .reset).1,((ss n).regular (.tag _)).1]) _
    (fun n => by rw [(ss n).raw]; obtain ⟨_,h⟩ := (ss n).valid; exact (ss n).model.isAttractor h)
    (fun n i _ hx => (ss n).flat i hx)
  let cert (n : ℕ) := Classical.choice (hpath n).2.2.2.2
  have hc (n : ℕ) := by
    have h := (hpath (n+1)).2.1
    dsimp only [radius] at h; rw [dite_eq_left (hpath n).2.2.2.2] at h
    exact (cert n).persists _ K hreg hK fun i x hx =>
      ⟨(near (n+1) i x hx).1.trans h,(near (n+1) i x hx).2.trans h⟩
  have hz : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) Filter.atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hμ := Covers.hausdorffMeasure_eq_zero_of_covers ht (fun n => (cert n).cover)
    (fun n => (hc n).1) hz fun n => (tsum_fintype _).trans_le (cert n).cost
  refine ⟨g,K,hreg,hgs,hK,?_,le_antisymm (dimH_le_of_hausdorffMeasure_ne_top
      (by rw [Real.coe_toNNReal t ht.le,hμ]; exact ENNReal.zero_ne_top))
      (le_of_tendsto (ENNReal.tendsto_ofReal hv) (.of_forall fun n => (hc n).2.1)),hμ,hflat⟩
  rintro ⟨u,w,huw,h⟩
  obtain ⟨n,hn⟩ := hW (u,w)
  obtain ⟨x,hx,hne⟩ := (hn ▸ (hc n).2.2 : (u,w).1 ≠ (u,w).2 → _) huw
  exact hne (h hx)

end SmoothDimensionDrop.DiagonalExtension
