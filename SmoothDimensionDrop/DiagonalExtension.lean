module

public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.NormalizedLimit

@[expose] public section

namespace SmoothDimensionDrop.DiagonalExtension

open Set Filter Topology Metric
open scoped ENNReal ContDiff
open FiniteStage IndexedCopies BlockGeometry RecordedStage

/-- Iterate single finite refinements. The radius retained at round n is chosen
after its cover, dimension estimate and word witness are known. -/
theorem of_refinement {O C : Type*} [Fintype O] [Nonempty O] [Fintype C]
    {F : O → ℝ → ℝ} {α t T ρ η a R r p γ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t) (hr : 0 < r) (hr1 : r < 1)
    (hf : ∀ i, RegularBranch α (F i))
    (hwgt : ρ + (Fintype.card (Option C) : ℝ)*r^T = 1)
    (hγ : 0 < γ) (hd₀ : 2*γ < r) (hcont : r+2*γ < 1) (hη : |a-p|+r+2*γ ≤ η)
    (base : Stage (C := C) F α t r a R) (hinit : ∀ i, copies base.model i = fun x => r*x+a)
    (refine_one : Refinable (C := C) F α t r a R) :
    NormalizedLimit.NormalizedExtension F α t T ρ η := by
  classical
  let : Nonempty (Letter O C) := ⟨.reset⟩
  obtain ⟨v,u,hv,hexp⟩ := RetainedRound.exponents ht
  obtain ⟨W,hW⟩ := RetainedRound.enumerate (A := Letter O C)
  let ε := fun n : ℕ => (1/2:ℝ)^n
  let S := Stage (C := C) F α t r a R
  let Cert := fun n (s : S) => RetainedRound.Certificate s.model.raw α t (v n) (ε n) (W n).1 (W n).2
  let State : ℕ → Type _ := fun n => match n with
    | 0 => S
    | j+1 => (s : S) × Cert j s
  let stage : (n : ℕ) → State n → S := fun n => match n with
    | 0 => id
    | _+1 => Sigma.fst
  let radius : (n : ℕ) → State n → ℝ := fun n => match n with
    | 0 => fun _ => 1
    | j+1 => fun s => s.2.radius
  have hrpos (n : ℕ) (s : State n) : 0 < radius n s := by
    cases n with
    | zero => exact one_pos
    | succ j => exact s.2.positive
  let step := fun (n : ℕ) (s : State n) (s' : State (n+1)) (d : ℝ) =>
    ∀ i l, l ≤ n+2 → ∀ x, |iteratedDeriv l (fun y => copies s'.1.model i y -
      copies (stage n s).model i y) x| ≤ d
  have next (n : ℕ) (ss : State n) (d : ℝ) (hd : 0 < d) :
      ∃ s', step n ss s' d := by
    let s := stage n ss
    obtain ⟨s',hinc,hDim,hsep⟩ := refine_one s (v n) d (n+2) (W n).1 (W n).2
      (hexp n).1 ((hexp n).2.1.trans (hexp n).2.2) hd
    obtain ⟨b,hb⟩ := s'.valid
    obtain ⟨p,hp,hlim⟩ := s'.negative
    obtain ⟨m,U,ho,hU,hmesh,hcost⟩ := RecordedCovers.small_open_cover s'.model hb ht.le
      (s'.effective_regular hf hr hr1) hp hlim (pow_pos (by norm_num : (0:ℝ)<1/2) n)
    obtain ⟨c⟩ := RetainedRound.certify hα s'.regular (s'.model.isAttractor hb)
      (hexp n).1 hDim _ _ hsep U ho hU hmesh hcost
    exact ⟨⟨s',c⟩,hinc⟩
  obtain ⟨ss,d,hbase,hdγ,hpath⟩ := RoundInduction.choose_rounds (S := State) base hγ radius hrpos step next
  let sn := fun n => stage n (ss n)
  let G := fun n => copies (sn n).model
  have hg (n : ℕ) : combine F (G n) = (sn n).model.raw := (sn n).raw
  let hcert (n : ℕ) : RetainedRound.Certificate (combine F (G (n+1))) α t (v n) (ε n) (W n).1 (W n).2 :=
    (hg (n+1)).symm ▸ (ss (n+1)).2
  refine NormalizedLimit.of_rounds hα hα₁ ht.le hr hf hwgt G d (fun n => (hpath n).1.le)
    (fun n => (hpath n).2.2.1) (by linarith) (by linarith) (by linarith) ?_
    (fun n => (sn n).smooth_copies) (fun n => (hpath n).2.2.2) (fun n => (sn n).maps)
    (fun n => (sn n).model.attractor) ?_ (fun n i _ hx => (sn n).flat i hx) v hv W hW hcert ?_
  · intro i; change copies (stage 0 (ss 0)).model i = _; rw [hbase]; exact hinit i
  · intro n; rw [hg]; obtain ⟨_,h⟩ := (sn n).valid; exact (sn n).model.isAttractor h
  · intro n
    change 2*d (n+1) ≤ (hcert n).radius
    rw [show (hcert n).radius = (ss (n+1)).2.radius from
      RetainedRound.radius_cast (hg (n+1)).symm ((ss (n+1)).2)]
    exact (hpath (n+1)).2.1

end SmoothDimensionDrop.DiagonalExtension
