module

public import SmoothDimensionDrop.BlockSeparation
public import SmoothDimensionDrop.SynchronizedBlocks

@[expose] public section

/-! # Dimension of a freely concatenable family of recorded blocks -/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

/-- Joint measurability of a coded block family uses just the finite block
alphabet; no ambient extension of the parameter box is needed. -/
theorem measurable_block_project {Θ A B : Type*} [MeasurableSpace Θ] [MeasurableSpace B]
    [Finite B] [MeasurableSingletonClass B] {N : ℕ} (word : B → Fin (N+1) → A)
    (g : Θ → A → ℝ → ℝ) (hgm : ∀ a, Measurable fun p : Θ × unitInterval => g p.1 a p.2)
    {b : ℝ} (hg : ∀ z, Contracts (g z) b) (hb : 0 ≤ b) (hb' : b < 1) :
    Measurable (fun p : Θ × (ℕ → B) => project (g p.1) (flatten word p.2)) := by
  have hm (n k : ℕ) : Measurable fun p : Θ × (ℕ → B) =>
      prefixValue (g p.1) n (drop k (flatten word p.2)) 0 := by
    induction n generalizing k with
    | zero => exact measurable_const
    | succ n ih =>
      let i : Fin (N+1) := ⟨k%(N+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      have H : Measurable fun p : (Θ × unitInterval) × B => g p.1.1 (word p.2 i) p.1.2 :=
        measurable_from_prod_countable_left fun v => hgm (word v i)
      have hs (v : ℕ → A) : shift (drop k v) = drop (k+1) v := by
        funext j; simp only [shift,drop]; congr 1; omega
      simp only [prefixValue]
      change Measurable fun p : Θ × (ℕ → B) => g p.1 (flatten word p.2 (0+k))
        (prefixValue (g p.1) n (shift (drop k (flatten word p.2))) 0)
      simp only [Nat.zero_add,hs]
      exact H.comp ((measurable_fst.prodMk ((ih (k+1)).subtype_mk (h := fun p => prefix_mem (hg p.1) n _ ⟨le_rfl,zero_le_one⟩))).prodMk
        ((measurable_pi_apply (k/(N+1))).comp measurable_snd))
  exact measurable_of_tendsto_metrizable' atTop (fun n => hm n 0)
    (tendsto_pi_nhds.mpr fun p => tendsto_project (hg p.1) hb hb' _)

/-- Restoring the incomplete block at the first effective mismatch costs
at most `N+1` applications of the common lower contraction bound. -/
theorem first_block_lower {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A)
    {g : A → ℝ → ℝ} {b : ℝ} (hg : Contracts g b) (hb : 0 ≤ b) (hb' : b < 1)
    (c : ℝ≥0) (hc : c ≤ 1) (hlow : ∀ a, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (c : ℝ≥0∞)*edist x y ≤ edist (g a x) (g a y))
    (x y : ℕ → B) (l : ℕ) (hl : l ≤ N+1)
    (h : ∀ i < l, flatten word x i = flatten word y i) :
    (c : ℝ≥0∞)^(N+1) * edist (project g (drop l (flatten word x))) (project g (drop l (flatten word y))) ≤
       edist (project g (flatten word x)) (project g (flatten word y)) := by
  let X := project g (drop l (flatten word x))
  let Y := project g (drop l (flatten word y))
  have hlev : (c : ℝ≥0∞) ^ (N+1) ≤ (c : ℝ≥0∞)^l :=
    pow_le_pow_right_of_le_one' (by exact_mod_cast hc) hl
  calc
    _ ≤ (c : ℝ≥0∞)^l * edist X Y := by gcongr
    _ ≤ edist (prefixValue g l (flatten word x) X) (prefixValue g l (flatten word x) Y) :=
      prefix_lower hg c hlow l _ (project_mem hg hb hb' _) (project_mem hg hb hb' _)
    _ = _ := by
      rw [prefix_congr g l h Y, ← unroll hg hb hb' l (flatten word x),
        ← unroll hg hb hb' l (flatten word y)]

/-- The geometric block criterion. Each block ends in the unchanged gap branch.
Distinct effective blocks can be concatenated freely, their secants have lower
bounds `m`, and the sum of the `u`-powers of these bounds exceeds one.
Every measurable target containing these block codes consequently has Hausdorff
dimension at least `u` for almost every translation in the box. -/
theorem synchronized_dimension {O B : Type*} [Fintype O] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {n N : ℕ}
    (Q : Fin (n+1) → Set ℝ) (hQ : ∀ i, Bornology.IsBounded (Q i))
    (F : O → ℝ → ℝ) (G : Feasible F) {r d b : ℝ}
    (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch F r d (fun i => z i)) b)
    (hj : ∀ (z : ∀ i, Q i) a, component a = none →
      MapsTo (branch F r d (fun i => z i) a) unitInterval G.gap)
    (word : B → Fin (N+1) → Letter O (Fin (n+1))) (hinj : Function.Injective word)
    (hreset : ∀ i, word i (Fin.last N) = .reset)
    (c : ℝ≥0) (hc : 0 < c) (hc' : c ≤ 1)
    (hlow : ∀ (z : ∀ i, Q i) a, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (c : ℝ≥0∞)*edist x y ≤ edist (branch F r d (fun i => z i) a x) (branch F r d (fun i => z i) a y))
    (m : B → ℝ≥0) (hm : ∀ i, 0 < m i) (hm' : ∀ i, m i ≤ 1)
    (hblock : ∀ (z : ∀ i, Q i) i, ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (m i : ℝ≥0∞)*edist x y ≤ edist (blockEval (branch F r d (fun i => z i)) word i x)
        (blockEval (branch F r d (fun i => z i)) word i y))
    (u : ℝ≥0) (hu : u < 1) (hZ : 1 < ∑ i, m i ^ (u : ℝ))
    (K : (∀ i, Q i) → Set ℝ) (hK : ∀ z, MeasurableSet (K z))
    (hmem : ∀ (z : ∀ i, Q i) x, project (branch F r d (fun i => z i)) (flatten word x) ∈ K z) :
    ∀ᵐ z ∂Measure.pi (fun i => sliceMeasure (Q i)), (u : ℝ≥0∞) ≤ dimH (K z) := by
  let g (z : ∀ i, Q i) := branch F r d (fun i => z i)
  let μ := Measure.pi (fun i => sliceMeasure (Q i))
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  have hFm (i) : Measurable fun x : unitInterval => F i x := (G.cont i).domRestrict.measurable
  have hgm (a) : Measurable fun p : (∀ i, Q i) × unitInterval => g p.1 a p.2 := by
    cases a with
    | old i => exact (hFm i).comp measurable_snd
    | reset => exact (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).add_const _
    | tag i =>
      exact ((measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).add_const _).add
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  obtain ⟨C,hC,hfirst⟩ := first_symbol_energy Q hQ F hFm G hr hr3 hb hb' u.coe_nonneg
    (show (u : ℝ) < 1 from hu) hg hj N
  let L : ℝ≥0 := c^(N+1)
  have hL : 0 < L := pow_pos hc _
  have hC' : (L : ℝ≥0∞) ^ (-(u : ℝ)) * C < ∞ := ENNReal.mul_lt_top
    ((ENNReal.rpow_ne_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hL.ne') ENNReal.coe_ne_top).lt_top) hC
  apply ae_dimH_of_blockWeights μ (fun i => m i ^ (u : ℝ))
    (fun i => NNReal.rpow_pos (hm i)) (fun i => NNReal.rpow_le_one (hm' i) u.coe_nonneg)
    hZ (fun z x => project (g z) (flatten word x))
    (measurable_block_project word g hgm hg hb hb') K hK hmem u hC'
  intro j x y hxy hdiff
  let x' := drop j x
  let y' := drop j y
  obtain ⟨l,hl,hpre,hneq⟩ := first_mismatch word hinj x' y' (by simpa [x',y',drop] using hdiff)
  let ω := drop l (flatten word x')
  let τ := drop l (flatten word y')
  have hvisit (v : ℕ → B) : ∃ k ≤ N, component (shift (drop l (flatten word v)) k) = none := by
    obtain ⟨k,hk,h⟩ := flatten_reset word hreset v (l+1)
    refine ⟨k,hk,?_⟩
    have he : shift (drop l (flatten word v)) k = flatten word v (k+(l+1)) := by
      unfold shift drop; congr 1; omega
    rw [he,h]; rfl
  have htail := hfirst ω τ (by simpa [ω,τ,drop] using hneq) (hvisit x') (hvisit y')
  let M : ℝ≥0 := ∏ i : Fin j, m (x i)
  have hrest (z : ∀ i, Q i) : (↑(L*M) : ℝ≥0∞) * edist (project (g z) ω) (project (g z) τ) ≤
      edist (project (g z) (flatten word x)) (project (g z) (flatten word y)) := by
    rw [ENNReal.coe_mul, mul_comm (L : ℝ≥0∞), mul_assoc]
    have A := first_block_lower word (hg z) hb hb' c hc' (hlow z) x' y' l hl.le hpre
    have D := common_blocks_lower word (hg z) hb hb' m (hblock z) j x y hxy
    change (M : ℝ≥0∞) * ((L : ℝ≥0∞) * _) ≤ _
    exact (mul_le_mul_right (by simpa only [L,ENNReal.coe_pow] using A) _).trans
      (by simpa only [M, ENNReal.ofNNReal_finsetProd] using D)
  have hmeas (v : ℕ → Letter O (Fin (n+1))) : Measurable (fun z => project (g z) v) :=
    measurable_project_at_on g hgm hg hb hb' v
  have H := (restorePrefix_energy μ u.coe_nonneg (((hmeas ω).edist (hmeas τ)).pow_const _) hrest).trans
    (mul_le_mul_right htail _)
  have hprod : (M : ℝ≥0∞) ^ (-(u : ℝ)) =
      ∏ i : Fin j, (↑(m (x i) ^ (u : ℝ)) : ℝ≥0∞)⁻¹ := by
    rw [show (M : ℝ≥0∞) = ∏ i : Fin j, (m (x i) : ℝ≥0∞) by simp [M]]
    rw [← ENNReal.prod_rpow_of_ne_top (fun i _ => ENNReal.coe_ne_top)]
    apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.rpow_neg, ENNReal.coe_rpow_of_nonneg _ u.coe_nonneg]
  convert H using 1
  rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top, hprod]
  ac_rfl

end SmoothDimensionDrop.BlockGeometry
