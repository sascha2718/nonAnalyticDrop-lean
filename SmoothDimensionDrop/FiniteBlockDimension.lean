module

public import SmoothDimensionDrop.StageStability

@[expose] public section

/-! # Geometric block estimates indexed by the actual finite set of translation coefficients -/

namespace SmoothDimensionDrop.BlockGeometry

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

def relabel {O E D : Type*} (e : E ≃ D) : Letter O E ≃ Letter O D where
  toFun
    | .old i => .old i
    | .reset => .reset
    | .tag a => .tag (e a)
  invFun
    | .old i => .old i
    | .reset => .reset
    | .tag a => .tag (e.symm a)
  left_inv := by rintro (i|_|a) <;> simp
  right_inv := by rintro (i|_|a) <;> simp

theorem prefixValue_relabel {A S : Type*} (l : A → S) {f : A → ℝ → ℝ} {g : S → ℝ → ℝ}
    (hg : ∀ a, g (l a) = f a) (n : ℕ) (v : ℕ → A) (x : ℝ) :
    prefixValue g n (l ∘ v) x = prefixValue f n v x := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change g (l (v 0)) (prefixValue g n (l ∘ shift v) x) = f (v 0) (prefixValue f n (shift v) x)
    rw [hg, ih]

theorem project_relabel {A S : Type*} (l : A → S) {f : A → ℝ → ℝ} {g : S → ℝ → ℝ}
    (hg : ∀ a, g (l a) = f a) (v : ℕ → A) : project g (l ∘ v) = project f v := by
  unfold project
  congr 1
  exact funext fun n => prefixValue_relabel l hg n v 0

/-- The block estimate in the original indexing of the translated branches.
This allows the physical gate × copy indices and their product Lebesgue
measure to pass directly from one stage to the next. -/
theorem finite_synchronized_dimension {O E B : Type*} [Fintype O] [Fintype E] [Nonempty E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {N : ℕ}
    (Q : E → Set ℝ) (hQ : ∀ i, Bornology.IsBounded (Q i))
    (F : O → ℝ → ℝ) (G : Feasible F) {r d b : ℝ}
    (hr : 0 ≤ r) (hr3 : r < 1/3) (hb : 0 ≤ b) (hb' : b < 1)
    (hg : ∀ z : ∀ i, Q i, Contracts (branch F r d (fun i => z i)) b)
    (hj : ∀ (z : ∀ i, Q i) a, component a = none →
      MapsTo (branch F r d (fun i => z i) a) unitInterval G.gap)
    (word : B → Fin (N+1) → Letter O E) (hinj : Function.Injective word)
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
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := E)).ne'
  let e : Fin (n+1) ≃ E := (finCongr hn.symm).trans (Fintype.equivFin E).symm
  let pp := MeasurableEquiv.piCongrLeft (fun i => ↥(Q i)) e
  let l : Letter O E ≃ Letter O (Fin (n+1)) := relabel e.symm
  let f (z : ∀ i, Q i) := branch F r d (fun i => (z i : ℝ))
  let g (z : ∀ i, Q (e i)) := branch F r d (fun i => (z i : ℝ))
  let v (a : B) := l ∘ word a
  have hfg (z : ∀ i, Q (e i)) (a : Letter O E) : g z (l a) = f (pp z) a := by
    cases a with
    | old i => rfl
    | reset => rfl
    | tag a =>
      obtain ⟨j,rfl⟩ := e.surjective a
      funext x
      simp [g,f,l,relabel,branch,pp, MeasurableEquiv.piCongrLeft_apply_apply]
  have hcg (z : ∀ i, Q (e i)) : Contracts (g z) b := by
    constructor
    · intro i; obtain ⟨a,rfl⟩ := l.surjective i
      rw [hfg]; exact (hg (pp z)).maps a
    · intro i; obtain ⟨a,rfl⟩ := l.surjective i
      rw [hfg]; exact (hg (pp z)).bound a
  have hjg (z : ∀ i, Q (e i)) (a) (ha : component a = none) :
      MapsTo (g z a) unitInterval G.gap := by
    obtain ⟨a,rfl⟩ := l.surjective a
    rw [hfg]; apply hj
    cases a <;> exact ha
  have hlg (z : ∀ i, Q (e i)) (a) : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (c : ℝ≥0∞)*edist x y ≤ edist (g z a x) (g z a y) := by
    obtain ⟨a,rfl⟩ := l.surjective a
    rw [hfg]; exact hlow _ _
  have hbg (z : ∀ i, Q (e i)) (i : B) : blockEval (g z) v i = blockEval (f (pp z)) word i := by
    funext x
    exact prefixValue_relabel l (hfg z) (N+1) (flatten word (fun _ => i)) x
  have hmev (z : ∀ i, Q (e i)) (x : ℕ → B) : project (g z) (flatten v x) ∈ K (pp z) := by
    change project (g z) (l ∘ flatten word x) ∈ K (pp z)
    rw [project_relabel l (hfg z)]
    exact hmem _ _
  have hv : Function.Injective v := by
    intro a b he
    exact hinj (funext fun i => l.injective (congrFun he i))
  have hrst (i : B) : v i (Fin.last N) = .reset := by change l (word i _) = _; rw [hreset]; rfl
  let μ := Measure.pi (fun i => sliceMeasure (Q (e i)))
  have : ∀ i, IsFiniteMeasure (sliceMeasure (Q i)) := fun i => finite_sliceMeasure (hQ i)
  have hmp : MeasurePreserving pp μ (Measure.pi (fun i => sliceMeasure (Q i))) :=
    measurePreserving_piCongrLeft (fun i => sliceMeasure (Q i)) e
  rw [← hmp.map_eq, pp.measurableEmbedding.ae_map_iff]
  apply synchronized_dimension (fun i => Q (e i)) (fun i => hQ (e i)) F G hr hr3 hb hb'
    hcg hjg v hv hrst c hc hc' hlg m hm hm' _ u hu hZ (fun z => K (pp z)) (fun z => hK _) hmev
  intro z i
  change ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, _ ≤ edist (blockEval (g z) v i x) (blockEval (g z) v i y)
  rw [hbg]
  exact hblock _ _

end SmoothDimensionDrop.BlockGeometry
