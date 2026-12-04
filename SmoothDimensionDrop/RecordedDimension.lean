module

public import SmoothDimensionDrop.BlockSeparation
public import SmoothDimensionDrop.SynchronizedBlocks

@[expose] public section

/-! # Dimension of a freely concatenable family of recorded blocks -/

namespace SmoothDimensionDrop.BlockGeometry

open Set MeasureTheory
open scoped ENNReal NNReal
open SmoothDimensionDrop.TranslationEnergy

/-- The geometric block criterion. Distinct effective blocks can be concatenated freely,
their secants have lower bounds `m`, and the sum of the `u`-powers of these bounds exceeds
one. Every measurable target containing these block codes consequently has Hausdorff
dimension at least `u` for almost every translation in the box. -/
theorem synchronized_dimension {E B : Type*} [Fintype E] [Fintype B] {N : ℕ}
    (Q : E → Set ℝ) (hQ : ∀ i, Bornology.IsBounded (Q i)) {r b : ℝ}
    (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch r (fun i => z i)) b)
    (hj : ∀ (z : ∀ i, Q i) a, a ≠ .old → MapsTo (branch r (fun i => z i) a) (Icc 0 1) gap)
    (word : B → Fin (N+1) → Letter E) (hinj : Function.Injective word)
    (c : ℝ≥0) (hc : 0 < c) (hc' : c ≤ 1)
    (hlow : ∀ (z : ∀ i, Q i) a, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, (c : ℝ≥0∞)*edist x y ≤
      edist (branch r (fun i => z i) a x) (branch r (fun i => z i) a y))
    (m : B → ℝ≥0) (hm : ∀ i, 0 < m i) (hm' : ∀ i, m i ≤ 1)
    (hblock : ∀ (z : ∀ i, Q i) i, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (m i : ℝ≥0∞)*edist x y ≤ edist (blockEval (branch r (fun i => z i)) word i x)
        (blockEval (branch r (fun i => z i)) word i y))
    (u : ℝ≥0) (hu : u < 1) (hZ : 1 < ∑ i, m i ^ (u : ℝ))
    (K : (∀ i, Q i) → Set ℝ) (hK : ∀ z, MeasurableSet (K z))
    (hmem : ∀ (z : ∀ i, Q i) x, project (branch r (fun i => z i)) (flatten word x) ∈ K z) :
    ∀ᵐ z ∂Measure.pi (fun i => sliceMeasure (Q i)), (u : ℝ≥0∞) ≤ dimH (K z) := by
  classical
  let : MeasurableSpace B := ⊤
  have : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
  let g (z : ∀ i, Q i) := branch r (fun i => z i)
  let μ := Measure.pi (fun i => sliceMeasure (Q i))
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  have hgm (a) : Measurable fun p : (∀ i, Q i) × Icc (0:ℝ) 1 => g p.1 a p.2 := by
    cases a <;> simp only [g, branch, seed] <;> fun_prop
  obtain ⟨C,hC,hfirst⟩ := first_symbol_energy Q hQ hr hr3 hb hb' u.coe_nonneg
    (show (u : ℝ) < 1 from hu) hg hgm hj
  let L : ℝ≥0 := c^(N+1)
  have hC' : (L : ℝ≥0∞) ^ (-(u : ℝ)) * C < ∞ := ENNReal.mul_lt_top ((ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.coe_ne_zero.mpr (pow_pos hc _).ne') ENNReal.coe_ne_top).lt_top) hC
  have hπ : Measurable fun p : (∀ i, Q i) × (ℕ → B) => project (g p.1) (flatten word p.2) :=
    measurable_project_at_on (fun p : (∀ i, Q i) × (ℕ → B) => g p.1) (fun p => hg p.1) hb hb'
      (fun p => flatten word p.2) fun k =>
        (measurable_from_prod_countable_left (f := fun q : ((∀ i, Q i) × Icc (0:ℝ) 1) × B =>
          g q.1.1 (word q.2 ⟨k % (N+1), Nat.mod_lt _ (Nat.succ_pos _)⟩) q.1.2) fun v =>
            hgm (word v ⟨k % (N+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)).comp
          ((measurable_fst.fst.prodMk measurable_snd).prodMk
            ((measurable_pi_apply (k / (N+1))).comp measurable_fst.snd))
  apply ae_dimH_of_blockWeights μ (fun i => m i ^ (u : ℝ))
    (fun i => NNReal.rpow_pos (hm i)) (fun i => NNReal.rpow_le_one (hm' i) u.coe_nonneg)
    hZ (fun z x => project (g z) (flatten word x)) hπ K hK hmem u hC'
  intro j x y hxy hdiff
  let x' := drop j x
  let y' := drop j y
  obtain ⟨i, hi⟩ : ∃ i : Fin (N+1), word (x j) i ≠ word (y j) i := by
    simpa [funext_iff] using hinj.ne hdiff
  have hi' : flatten word x' i ≠ flatten word y' i := by
    rw [flatten_first, flatten_first]; show word (x (0+j)) i ≠ word (y (0+j)) i; rwa [zero_add]
  have H : ∃ l, flatten word x' l ≠ flatten word y' l := ⟨i, hi'⟩
  obtain ⟨l, hl, hpre, hneq⟩ : ∃ l < N+1, (∀ k : Fin l, flatten word x' k = flatten word y' k) ∧
      flatten word x' l ≠ flatten word y' l := ⟨Nat.find H, (Nat.find_min' H hi').trans_lt i.isLt,
    fun k => not_not.mp (Nat.find_min H k.isLt), Nat.find_spec H⟩
  let ω := drop l (flatten word x')
  let τ := drop l (flatten word y')
  have htail := hfirst ω τ (show flatten word x' (0+l) ≠ flatten word y' (0+l) by rwa [zero_add])
  let M : ℝ≥0 := ∏ i : Fin j, m (x i)
  have hrest (z : ∀ i, Q i) : ((M * L : ℝ≥0) : ℝ≥0∞) * edist (project (g z) ω) (project (g z) τ) ≤
      edist (project (g z) (flatten word x)) (project (g z) (flatten word y)) := by
    refine le_trans ?_ (restore_prefix _ _ m (fun _ => project_mem (hg z) hb hb' _) (fun X => by
      rw [project_prefix (hg z) hb hb' (word (X 0)) _ (flatten_first word X),
        show drop (N+1) (flatten word X) = flatten word (shift X) from funext fun i => by
          simp [drop,flatten,shift,Nat.add_div_right _ (Nat.succ_pos _), Nat.add_mod_right]]
      rfl) (hblock z) j x y hxy)
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.ofNNReal_finsetProd]
    refine mul_le_mul_right (le_trans ?_ (restore_prefix _ _ (fun _ => c)
      (project_mem (hg z) hb hb') (project_rec (hg z) hb hb') (hlow z) l _ _ hpre)) _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, L, ENNReal.coe_pow]
    exact mul_le_mul_left (pow_le_pow_right_of_le_one' (by exact_mod_cast hc') hl.le) _
  have hmeas (v : ℕ → Letter E) : Measurable (fun z => project (g z) v) :=
    measurable_project_at_on g hg hb hb' (fun _ => v) fun k => hgm (v k)
  calc _ ≤ ∫⁻ z, ((M * L : ℝ≥0) : ℝ≥0∞) ^ (-(u : ℝ)) *
        edist (project (g z) ω) (project (g z) τ) ^ (-(u : ℝ)) ∂μ := lintegral_mono fun z => by
          rw [← ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top (edist_ne_top _ _), ENNReal.rpow_neg,
            ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (hrest z) u.coe_nonneg)
    _ ≤ ((M * L : ℝ≥0) : ℝ≥0∞) ^ (-(u : ℝ)) * C := by
      rw [lintegral_const_mul _ (((hmeas ω).edist (hmeas τ)).pow_const _)]
      exact mul_le_mul_right htail _
    _ = _ := by
      rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
        ENNReal.ofNNReal_finsetProd, ← ENNReal.prod_rpow_of_ne_top fun _ _ => ENNReal.coe_ne_top]
      simp only [ENNReal.rpow_neg, ENNReal.coe_rpow_of_nonneg _ u.coe_nonneg]
      ring

end SmoothDimensionDrop.BlockGeometry
