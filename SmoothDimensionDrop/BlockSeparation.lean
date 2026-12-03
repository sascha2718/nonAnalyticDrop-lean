module

public import SmoothDimensionDrop.BlockGeometry

@[expose] public section

/-! # Separation of original branches after bounded returns to a gap -/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

/-- Points reachable from a gap image using at most `n` original letters. -/
def reach {O : Type*} (F : O → ℝ → ℝ) (J : Set ℝ) : ℕ → Set ℝ
  | 0 => J
  | n+1 => J ∪ ⋃ i, F i '' reach F J n

theorem base_subset_reach {O : Type*} (F : O → ℝ → ℝ) (J : Set ℝ) (n : ℕ) :
    J ⊆ reach F J n := by cases n <;> simp [reach]

theorem reach_subset {O : Type*} {F : O → ℝ → ℝ} {J S : Set ℝ}
    (hJ : J ⊆ S) (hF : ∀ i, MapsTo (F i) S S) (n : ℕ) : reach F J n ⊆ S := by
  induction n with
  | zero => exact hJ
  | succ n ih =>
    rintro x (hx | hx)
    · exact hJ hx
    · obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hF i (ih hy)

theorem compact_reach {O : Type*} [Finite O] {F : O → ℝ → ℝ} {J : Set ℝ}
    (hc : IsCompact J) (hJ : J ⊆ unitInterval)
    (hF : ∀ i, MapsTo (F i) unitInterval unitInterval)
    (hcont : ∀ i, ContinuousOn (F i) unitInterval) (n : ℕ) : IsCompact (reach F J n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact hc.union (isCompact_iUnion fun i => ih.image_of_continuousOn
      ((hcont i).mono (reach_subset hJ hF n)))

/-- Give all affine variants the same component marker, as they share the gap. -/
def component {O E : Type*} : Letter O E → Option O
  | .old i => some i
  | .reset | .tag _ => none

theorem project_mem_reach {O E : Type*} (F : O → ℝ → ℝ) {r d b : ℝ}
    (z : E → ℝ) (hg : Contracts (branch F r d z) b) (hb : 0 ≤ b) (hb' : b < 1)
    (J : Set ℝ) (hJ : ∀ a, component a = none → MapsTo (branch F r d z a) unitInterval J)
    (N : ℕ) (ω : ℕ → Letter O E) (hvisit : ∃ k ≤ N, component (ω k) = none) :
    project (branch F r d z) ω ∈ reach F J N := by
  induction N generalizing ω with
  | zero =>
    obtain ⟨_,hk,hm⟩ := hvisit
    rcases Nat.eq_zero_of_le_zero hk with rfl
    rw [project_rec hg hb hb' ω]
    exact hJ _ hm (project_mem hg hb hb' _)
  | succ N ih =>
    rw [project_rec hg hb hb' ω]
    cases h : ω 0 with
    | reset => exact base_subset_reach F J _ (hJ _ rfl (project_mem hg hb hb' _))
    | tag e => exact base_subset_reach F J _ (hJ _ rfl (project_mem hg hb hb' _))
    | old i =>
      right
      apply mem_iUnion.mpr
      refine ⟨i,_,ih (shift ω) ?_,rfl⟩
      obtain ⟨k,hk,hh⟩ := hvisit
      cases k with
      | zero => simp [h, component] at hh
      | succ k => exact ⟨k,by omega,hh⟩

/-- Finitely many pairwise disjoint compact subsets of the line have a common
positive lower gap, including when some of the pieces are empty. -/
theorem finite_compact_gap {A : Type*} [Fintype A] [Nonempty A] (S : A → Set ℝ)
    (hS : ∀ a, IsCompact (S a)) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, (κ : ℝ≥0∞) ≤ edist x y := by
  classical
  have H (i : A) : ∃ k : ℝ≥0, 0 < k ∧
      ∀ j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, (k : ℝ≥0∞) ≤ edist x y := by
    let T := ⋃ j : {j : A // i ≠ j}, S j
    have ht : IsCompact T := isCompact_iUnion fun j => hS j
    have hd : Disjoint (S i) T := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hdisj i j j.2) hx hj
    obtain ⟨k,hk,h⟩ := Metric.exists_pos_forall_lt_edist (hS i) ht.isClosed hd
    exact ⟨k,hk, fun j hij x hx y hy => (h x hx y (mem_iUnion.mpr ⟨⟨j,hij⟩,hy⟩)).le⟩
  choose k hk hgap using H
  refine ⟨Finset.univ.inf' Finset.univ_nonempty k,
    (Finset.lt_inf'_iff _).mpr (fun i _ => hk i), ?_⟩
  intro i j hij x hx y hy
  exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le _ (Finset.mem_univ i))).trans (hgap i j hij x hx y hy)

/-- Feasible sets needed to separate original first letters after a bounded
return to the gap image. Only their geometric properties are used here. -/
structure Feasible {O : Type*} (F : O → ℝ → ℝ) where
  region : Set ℝ
  gap : Set ℝ
  compact_gap : IsCompact gap
  gap_unit : gap ⊆ unitInterval
  gap_region : gap ⊆ region
  maps_region : ∀ i, MapsTo (F i) region region
  maps_unit : ∀ i, MapsTo (F i) unitInterval unitInterval
  cont : ∀ i, ContinuousOn (F i) unitInterval
  originals_disjoint : ∀ i j, i ≠ j → Disjoint (F i '' region) (F j '' region)
  gap_disjoint : ∀ i, Disjoint gap (F i '' region)

theorem original_gap {O : Type*} [Fintype O] (F : O → ℝ → ℝ) (G : Feasible F) (N : ℕ) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ {E : Type} {r d b : ℝ} (z : E → ℝ), Contracts (branch F r d z) b → 0 ≤ b → b < 1 →
      (∀ a, component a = none → MapsTo (branch F r d z a) unitInterval G.gap) →
      ∀ (ω τ : ℕ → Letter O E), component (ω 0) ≠ component (τ 0) →
      (∃ k ≤ N, component (shift ω k) = none) → (∃ k ≤ N, component (shift τ k) = none) →
      (κ : ℝ≥0∞) ≤ edist (project (branch F r d z) ω) (project (branch F r d z) τ) := by
  let R := reach F G.gap N
  have hR : IsCompact R := compact_reach G.compact_gap G.gap_unit G.maps_unit G.cont N
  have hRI : R ⊆ unitInterval := reach_subset G.gap_unit G.maps_unit N
  have hRO : R ⊆ G.region := reach_subset G.gap_region G.maps_region N
  let S : Option O → Set ℝ := fun a => a.elim G.gap (fun i => F i '' R)
  have hcompact (a) : IsCompact (S a) := by
    cases a with
    | none => exact G.compact_gap
    | some i => exact hR.image_of_continuousOn ((G.cont i).mono hRI)
  have hdisj (a b) (hab : a ≠ b) : Disjoint (S a) (S b) := by
    cases a with
    | none =>
      cases b with
      | none => contradiction
      | some j => exact (G.gap_disjoint j).mono_right (image_mono hRO)
    | some i =>
      cases b with
      | none => exact ((G.gap_disjoint i).mono_right (image_mono hRO)).symm
      | some j =>
        exact (G.originals_disjoint i j (fun h => hab (congrArg some h))).mono
          (image_mono hRO) (image_mono hRO)
  obtain ⟨κ,hκ,h⟩ := finite_compact_gap S hcompact hdisj
  refine ⟨κ,hκ,?_⟩
  intro E r d b z hg hb hb' hj ω τ hneq hω hτ
  have H (v : ℕ → Letter O E) (hv : ∃ k ≤ N, component (shift v k) = none) :
      project (branch F r d z) v ∈ S (component (v 0)) := by
    rw [project_rec hg hb hb' v]
    cases v 0 with
    | old i => exact mem_image_of_mem _ (project_mem_reach F z hg hb hb' G.gap hj N (shift v) hv)
    | reset => exact hj _ rfl (project_mem hg hb hb' _)
    | tag e => exact hj _ rfl (project_mem hg hb hb' _)
  exact h _ _ hneq _ (H ω hω) _ (H τ hτ)

/-- A first discrepancy is either geometrically separated in the feasible
images or belongs to two different affine variants. This uniform integral
bound holds for all addresses with a reset in each of the two bounded tails. -/
theorem first_symbol_energy {O : Type*} [Fintype O] {n : ℕ} (Q : Fin (n+1) → Set ℝ)
    (hQ : ∀ i, Bornology.IsBounded (Q i)) (F : O → ℝ → ℝ) (hFm : ∀ i, Measurable (fun x : unitInterval => F i x))
    (G : Feasible F) {r d b u : ℝ} (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1)
    (hu : 0 ≤ u) (hu' : u < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch F r d (fun i => z i)) b)
    (hj : ∀ (z : ∀ i, Q i) a, component a = none →
      MapsTo (branch F r d (fun i => z i) a) unitInterval G.gap) (N : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ ω τ : ℕ → Letter O (Fin (n+1)), ω 0 ≠ τ 0 →
      (∃ k ≤ N, component (shift ω k) = none) → (∃ k ≤ N, component (shift τ k) = none) →
      (∫⁻ z, edist (project (branch F r d (fun i => z i)) ω)
        (project (branch F r d (fun i => z i)) τ) ^ (-u)
        ∂Measure.pi (fun i => sliceMeasure (Q i))) ≤ C := by
  classical
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  obtain ⟨κ,hκ,hgap⟩ := original_gap F G N
  let μ := Measure.pi (fun i => sliceMeasure (Q i))
  let A := (κ : ℝ≥0∞) ^ (-u) * μ univ
  let B (e : Fin (n+1)) := (invSlope r hr3 : ℝ≥0∞) * (∫⁻ x : ℝ in Metric.ball 0 2, ‖x‖ₑ ^ (-u)) *
      (Measure.pi (fun j => sliceMeasure (Q (e.succAbove j)))) univ
  have ha : A < ∞ := ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hκ.ne') ENNReal.coe_ne_top))
    (measure_lt_top _ _)
  have hB (e) : B e < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (sliceKernel_integrable hu')) (measure_lt_top _ _)
  refine ⟨A+∑ e, B e, ENNReal.add_lt_top.mpr ⟨ha,ENNReal.sum_lt_top.mpr (fun i _ => hB i)⟩,?_⟩
  intro ω τ hne hω hτ
  by_cases h : component (ω 0) = component (τ 0)
  · have hbnd (ω' τ' : ℕ → Letter O (Fin (n+1))) e (h1 : ω' 0 = .tag e)
        (h2 : τ' 0 = .reset ∨ ∃ j ≠ e, τ' 0 = .tag j) :
        (∫⁻ z, edist (project (branch F r d (fun i => z i)) ω')
          (project (branch F r d (fun i => z i)) τ') ^ (-u) ∂μ) ≤ A+∑ i, B i :=
      (tagged_box_energy Q hQ F hFm hr hr3 hb hb' hg e ω' τ' h1 h2).trans
        ((Finset.single_le_sum (f := B) (fun _ _ => zero_le) (Finset.mem_univ e)).trans le_add_self)
    cases h1 : ω 0 <;> cases h2 : τ 0 <;> simp_all only [component, reduceCtorEq, Option.some.injEq, Letter.old.injEq,
      Letter.tag.injEq, ne_eq, not_true_eq_false, not_false_eq_true] 
    · simpa only [edist_comm] using hbnd τ ω _ h2 (Or.inl h1)
    · exact hbnd ω τ _ h1 (Or.inl h2)
    · exact hbnd ω τ _ h1 (Or.inr ⟨_,Ne.symm hne,h2⟩)
  · refine le_trans ?_ le_self_add
    change (∫⁻ z, _ ∂μ) ≤ A
    rw [show A = ∫⁻ _ : (∀ i, Q i), (κ : ℝ≥0∞) ^ (-u) ∂μ from (lintegral_const _).symm]
    apply lintegral_mono
    intro z
    dsimp only
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hgap (fun i => (z i : ℝ))
      (hg z) hb hb' (hj z) ω τ h hω hτ) hu)


end SmoothDimensionDrop.BlockGeometry
