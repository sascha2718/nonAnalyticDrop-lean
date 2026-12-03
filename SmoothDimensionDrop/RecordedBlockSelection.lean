module

public import SmoothDimensionDrop.RecordedDimension
public import SmoothDimensionDrop.RecordedPressure
public import SmoothDimensionDrop.IntervalGeometry

@[expose] public section

/-! # Extracting synchronized blocks from positive recorded pressure -/

namespace SmoothDimensionDrop.BlockGeometry

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal ContDiff
open TranslationEnergy RecordedPressure

/-- Record the observable on every successive tail of a raw address. -/
def recordStream {A S : Type*} (rec : (ℕ → A) → S) (x : ℕ → A) (i : ℕ) : S :=
  rec (drop i x)

theorem flatten_inside {A B : Type*} {N : ℕ} (word : B → Fin (N+1) → A) (x : ℕ → B)
    (q : ℕ) (i : Fin (N+1)) : flatten word x (i+q*(N+1)) = word (x q) i := by
  simp [flatten, Nat.add_mul_div_right _ _ (Nat.succ_pos N), Nat.div_eq_of_lt i.isLt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- A finite-lookahead recording with an unchanged reset produces distinct,
freely concatenable effective blocks of common length `n+2*k+1`. -/
theorem synchronized_family {A S B : Type*} (rec : (ℕ → A) → S) (reset : A) (d : S)
    (k n : ℕ) (hlook : ∀ x y, (∀ j ≤ k, x j = y j) → rec x = rec y)
    (hreset : ∀ x, x 0 = reset → rec x = d) (v : B → Fin n → S) (hv : Function.Injective v)
    (rep : B → ℕ → A) (hrep : ∀ b (i : Fin n), recordStream rec (rep b) i = v b i) :
    ∃ (raw : B → Fin (n+2*k+1) → A) (word : B → Fin (n+2*k+1) → S),
      Function.Injective word ∧ (∀ b, word b (Fin.last (n+2*k)) = d) ∧
      (∀ b (i : Fin n), word b ⟨i,by omega⟩ = v b i) ∧
      ∀ x : ℕ → B, recordStream rec (flatten raw x) = flatten word x := by
  let T := n+2*k+1
  let r (b : B) := pad reset n k (rep b) (fun _ => reset)
  let raw (b : B) (i : Fin T) := r b i
  let word (b : B) (i : Fin T) := rec (drop i (r b))
  have hfirst (b : B) (i : Fin n) : word b ⟨i,by dsimp [T]; omega⟩ = v b i := by
    rw [← hrep b i]
    apply hlook
    intro j hj
    change pad reset n k (rep b) (fun _ => reset) (j+i) = rep b (j+i)
    simp [pad,show j+(i : ℕ)<n+k by omega]
  refine ⟨raw,word,?_,?_,hfirst,?_⟩
  · intro b b' heq
    apply hv
    funext i
    rw [← hfirst b i, ← hfirst b' i, heq]
  · intro b
    apply hreset
    change pad reset n k (rep b) (fun _ => reset) (0+(n+2*k)) = reset
    simp [pad,show ¬n+2*k<n+k by omega]
  · intro x
    funext p
    let q := p/T
    let m := p%T
    have hT : 0<T := Nat.succ_pos _
    have hm : m<T := Nat.mod_lt _ hT
    have hp : p=m+q*T := by simpa [m,q,Nat.mul_comm] using (Nat.mod_add_div p T).symm
    have hval (j : ℕ) (hj : m+j<T) : flatten raw x (j+p) = r (x q) (j+m) := by
      have he : j+p = (j+m)+q*T := by omega
      rw [he]
      exact flatten_inside raw x q ⟨j+m,by omega⟩
    change rec (drop p (flatten raw x)) = rec (drop m (r (x q)))
    by_cases hh : m < n+k
    · apply hlook
      intro j hj
      exact hval j (by dsimp [T] at *; omega)
    · have hx : drop p (flatten raw x) 0 = reset := by
        change flatten raw x (0+p) = reset
        rw [hval 0 (by omega)]
        simp [r,pad,hh,show m<n+2*k+1 from hm]
      have hy : drop m (r (x q)) 0 = reset := by
        simp [drop,r,pad,hh,show m<n+2*k+1 from hm]
      rw [hreset _ hx,hreset _ hy]

/-- Positive pressure makes the partition sums exceed any prescribed constant. -/
theorem exists_large_part {Z : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hn : ∀ n, 0 < Z n)
    (h : Tendsto (fun n : ℕ => Real.log (Z n)/(n : ℝ)) atTop (𝓝 p)) (L : ℝ) :
    ∃ n : ℕ, L < Z n := by
  have h1 := h.eventually (lt_mem_nhds (show p/2 < p by linarith))
  obtain ⟨k,hk⟩ := eventually_atTop.mp h1
  obtain ⟨l,hl⟩ := exists_nat_gt (Real.log (max L 1)/(p/2))
  let N := k+l+1
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have ha := hk N (show k ≤ N by dsimp [N]; omega)
  have hl' := (div_lt_iff₀ (by linarith : 0<p/2)).mp hl
  have hNl : (l : ℝ) ≤ N := by exact_mod_cast (show l ≤ N by dsimp [N]; omega)
  have hb := (lt_div_iff₀ hN).mp ha
  have hex : Real.log (max L 1) < Real.log (Z N) := by
    nlinarith [mul_le_mul_of_nonneg_right hNl (le_of_lt (half_pos hp))]
  exact ⟨N,(le_max_left L 1).trans_lt ((Real.log_lt_log_iff
    (lt_of_lt_of_le zero_lt_one (le_max_right L 1)) (hn N)).mp hex)⟩

/-- The Lipschitz constant of a word is controlled by every one of its
derivatives, with the original bounded-distortion constant. -/
theorem wordLip_le_derivative {S : Type*} {α D : ℝ} {f : S → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i))
    (hD : ∀ w : List S, ∀ x ∈ I, ∀ y ∈ I, |derivWithin (wordMap f w) I x| ≤
      D*|derivWithin (wordMap f w) I y|) (w : List S) {y : ℝ} (hy : y ∈ I) :
    intervalLip (wordMap f w) ≤ D*|derivWithin (wordMap f w) I y| := by
  unfold intervalLip
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,zero_ne_one,rfl⟩
  · rintro q ⟨x,hx,t,ht,hxt,rfl⟩
    obtain ⟨p,hp,he⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hx ht
    rw [he,mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxt))]
    exact hD w p hp y hy

theorem word_derivative_lower {S : Type*} {α a : ℝ} {f : S → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (ha : 0 ≤ a)
    (hg : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|) (w : List S) {x : ℝ} (hx : x ∈ I) :
    a^w.length ≤ |derivWithin (wordMap f w) I x| := by
  induction w with
  | nil => simp [wordMap, derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one _ hx)]
  | cons i w ih =>
    rw [List.length_cons, pow_succ', IntervalGeometry.word_derivative hf i w hx, abs_mul]
    exact mul_le_mul (hg i _ (IntervalGeometry.word_mapsTo hf w hx)) ih (pow_nonneg ha _)
      (abs_nonneg _)

theorem padded_derivative_lower {S : Type*} {α D a : ℝ} {f : S → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (hD0 : 0 < D) (ha : 0 ≤ a)
    (hg : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|)
    (hD : ∀ w : List S, ∀ x ∈ I, ∀ y ∈ I, |derivWithin (wordMap f w) I x| ≤
      D*|derivWithin (wordMap f w) I y|) (v w : List S) {x : ℝ} (hx : x ∈ I) :
    intervalLip (wordMap f v)/D * a^w.length ≤ |derivWithin (wordMap f (v++w)) I x| := by
  have h := wordLip_le_derivative hf hD v (IntervalGeometry.word_mapsTo hf w hx)
  rw [wordMap_append, derivWithin_comp x
    ((IntervalGeometry.word_contDiffOn hf v).differentiableOn one_ne_zero _ (IntervalGeometry.word_mapsTo hf w hx))
    ((IntervalGeometry.word_contDiffOn hf w).differentiableOn one_ne_zero _ hx)
    (IntervalGeometry.word_mapsTo hf w), abs_mul]
  exact mul_le_mul ((div_le_iff₀ hD0).mpr (by simpa [mul_comm] using h))
    (word_derivative_lower hf ha hg w hx) (pow_nonneg ha _) (abs_nonneg _)

/-- The first `n` symbols of a synchronized block determine its word
decomposition, with exactly `2*k+1` padding symbols. -/
theorem block_split {S : Type*} {n k : ℕ} (w : Fin (n+2*k+1) → S) (v : Fin n → S)
    (h : ∀ i : Fin n, w ⟨i,by omega⟩ = v i) :
    ∃ suffix : List S, suffix.length=2*k+1 ∧ List.ofFn w = List.ofFn v ++ suffix := by
  refine ⟨(List.ofFn w).drop n,by simp only [List.length_drop,List.length_ofFn]; omega,?_⟩
  have ht : (List.ofFn w).take n = List.ofFn v := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      simpa only [List.getElem_take,List.getElem_ofFn] using h ⟨i,by simpa only [List.length_ofFn] using hj⟩
  rw [← ht,List.take_append_drop]

/-- Word derivatives are jointly continuous in the parameter and interval
point whenever the generator values and derivatives are. -/
theorem continuous_word_derivative {Θ S : Type*} [TopologicalSpace Θ] {α : ℝ}
    (f : Θ → S → ℝ → ℝ) (hf : ∀ z i, RegularBranch α (f z i))
    (hval : ∀ i, Continuous fun p : Θ × I => f p.1 i p.2)
    (hder : ∀ i, Continuous fun p : Θ × I => derivWithin (f p.1 i) I p.2) (w : List S) :
    Continuous (fun p : Θ × I => wordMap (f p.1) w p.2) ∧
    Continuous (fun p : Θ × I => derivWithin (wordMap (f p.1) w) I p.2) := by
  induction w with
  | nil =>
    refine ⟨continuous_subtype_val.comp continuous_snd,?_⟩
    simpa only [wordMap,List.foldr_nil,derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one _ (Subtype.property _))]
      using (continuous_const : Continuous (fun _ : Θ × I => (1:ℝ)))
  | cons i w ih =>
    let T (p : Θ × I) : Θ × I :=
      (p.1, ⟨wordMap (f p.1) w p.2,IntervalGeometry.word_mapsTo (hf p.1) w p.2.2⟩)
    have ht : Continuous T := continuous_fst.prodMk (ih.1.subtype_mk _)
    refine ⟨(hval i).comp ht,?_⟩
    convert ((hder i).comp ht).mul ih.2 using 1
    funext p
    exact IntervalGeometry.word_derivative (hf p.1) i w p.2.2

/-- Finite lower bounds strict at the centre hold on one common parameter
neighbourhood uniformly over the entire working interval. -/
theorem uniform_word_margin {Θ B : Type*} [TopologicalSpace Θ] [Finite B]
    (d : B → Θ × I → ℝ) (hd : ∀ b, Continuous (d b)) (z : Θ) (m : B → ℝ)
    (h : ∀ b (x : I), m b < d b (z,x)) :
    ∀ᶠ z' in 𝓝 z, ∀ b (x : I), m b < d b (z',x) := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Filter.eventually_all.mpr
  intro b
  let S := {p : Θ × I | m b < d b p}
  have hS : IsOpen S := isOpen_lt continuous_const (hd b)
  have hsub : ({z} : Set Θ) ×ˢ (univ : Set I) ⊆ S := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have he : q=z := hq
    simpa [S,he] using h b x
  obtain ⟨U,V,hU,_,hz,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hS hsub
  filter_upwards [hU.mem_nhds (hz (mem_singleton z))] with q hq x
  exact hUV ⟨hq,hV (mem_univ x)⟩


theorem prefixValue_wordMap {S : Type*} (g : S → ℝ → ℝ) (n : ℕ) (v : ℕ → S) (x : ℝ) :
    prefixValue g n v x = wordMap g (List.ofFn (fun i : Fin n => v i)) x := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,show prefixValue g (n+1) v x = g (v 0) (prefixValue g n (shift v) x) from rfl,
      ih (shift v)]
    rfl

theorem blockEval_wordMap {S B : Type*} {N : ℕ} (g : S → ℝ → ℝ)
    (word : B → Fin (N+1) → S) (b : B) (x : ℝ) :
    blockEval g word b x = wordMap g (List.ofFn (word b)) x := by
  simp [blockEval,prefixValue_wordMap,flatten_first]

theorem wordLip_mem {S : Type*} {α a b : ℝ} {f : S → ℝ → ℝ}
    (hf : ∀ i, RegularBranch α (f i)) (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hlo : ∀ i, ∀ x ∈ I, a ≤ |derivWithin (f i) I x|) (hhi : ∀ i, intervalLip (f i) ≤ b)
    (w : List S) : 0 < intervalLip (wordMap f w) ∧ intervalLip (wordMap f w) ≤ 1 := by
  have hzero : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have hone : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  constructor
  · obtain ⟨v,hv,he⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn hf w) hone hzero
    have hl := IntervalGeometry.lip_bound (IntervalGeometry.word_contDiffOn hf w) hone hzero
    rw [he] at hl
    simp only [sub_zero,abs_one,mul_one] at hl
    exact (pow_pos ha w.length).trans_le ((word_derivative_lower hf ha.le hlo w hv).trans hl)
  · unfold intervalLip
    apply csSup_le
    · exact ⟨_,0,hzero,1,hone,zero_ne_one,rfl⟩
    · rintro v ⟨x,hx,y,hy,hxy,rfl⟩
      apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr
      exact (IntervalGeometry.word_distance hf hb hhi w hx hy).trans
        (mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb') (abs_nonneg _))

/-- Positive recorded pressure supplies a finite window and positive block
weights with sum of their `u`-powers greater than one. All those lower secant
bounds hold uniformly throughout a single neighbourhood of the frozen
parameters. The effective words lift to actual raw concatenations. -/
theorem select_positive_blocks {Θ A S : Type*} [TopologicalSpace Θ] [Fintype S] [Nonempty S]
    (rec : (ℕ → A) → S) (reset : A) (d : S) (k : ℕ)
    (hlook : ∀ x y, (∀ j ≤ k, x j = y j) → rec x = rec y)
    (hreset : ∀ x, x 0 = reset → rec x = d) (f : Θ → S → ℝ → ℝ) {α : ℝ} (hα : 0 < α)
    (hf : ∀ z i, RegularBranch α (f z i))
    (hval : ∀ i, Continuous fun p : Θ × I => f p.1 i p.2)
    (hder : ∀ i, Continuous fun p : Θ × I => derivWithin (f p.1 i) I p.2)
    (z₀ : Θ) (u : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (hpressure : Tendsto (fun n : ℕ => Real.log (part (range (recordStream rec))
      (fun w => intervalLip (wordMap (f z₀) w) ^ (u : ℝ)) n)/(n : ℝ)) atTop (𝓝 p)) :
    ∃ n : ℕ, let B := ↥(prefixes (range (recordStream rec)) n)
      ∃ (raw : B → Fin (n+2*k+1) → A) (word : B → Fin (n+2*k+1) → S) (m : B → ℝ≥0),
        Function.Injective word ∧ (∀ i, word i (Fin.last (n+2*k)) = d) ∧
        (∀ x, recordStream rec (flatten raw x) = flatten word x) ∧
        (∀ i, 0 < m i) ∧ (∀ i, m i ≤ 1) ∧ 1 < ∑ i, m i ^ (u : ℝ) ∧
        ∀ᶠ z in 𝓝 z₀, ∀ i, ∀ x ∈ I, ∀ y ∈ I,
          (m i : ℝ≥0∞)*edist x y ≤ edist (blockEval (f z) word i x) (blockEval (f z) word i y) := by
  classical
  let X := range (recordStream rec)
  let L (w : List S) := intervalLip (wordMap (f z₀) w)
  let Z := part X (fun w => L w ^ (u : ℝ))
  obtain ⟨a,b,_,ha,hb,hb',_,hhi,hlo,_⟩ := IntervalGeometry.generator_bounds (hf z₀)
  obtain ⟨D,hD,hdis⟩ := IntervalGeometry.bounded_distortion hα (hf z₀)
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlow (i) (x) (hx : x ∈ I) : c ≤ |derivWithin (f z₀ i) I x| := (min_le_left _ _).trans (hlo i x hx)
  have hL (w) : 0 < L w ∧ L w ≤ 1 := wordLip_mem (hf z₀) hc hb hb'.le hlow hhi w
  let a₀ := c^(2*k+1)/(2*D)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hapos : 0 < a₀ := div_pos (pow_pos hc _) (by positivity)
  have hal : a₀ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    have : c^(2*k+1) ≤ 1 := pow_le_one₀ hc.le hc1
    linarith
  have hZ (n : ℕ) : 0 < Z n := by
    let raw : ℕ → A := fun _ => reset
    let v : Fin n → S := fun i => recordStream rec raw i
    have hv : Occurs X v := ⟨_,⟨raw,rfl⟩,fun _ => rfl⟩
    unfold Z part
    apply Finset.sum_pos'
    · intro w _
      split_ifs <;> first | positivity | exact Real.rpow_nonneg (hL _).1.le _
    · exact ⟨v,Finset.mem_univ _,by simpa [hv] using Real.rpow_pos_of_pos (hL (List.ofFn v)).1 (u : ℝ)⟩
  obtain ⟨n,hn⟩ := exists_large_part hp hZ hpressure ((a₀ ^ (u : ℝ))⁻¹)
  let W := prefixes X n
  let B := ↥W
  have hrep (b : B) : ∃ x, ∀ i : Fin n, recordStream rec x i = b.1 i := by
    have hb : Occurs X b.1 := (Finset.mem_filter.mp b.2).2
    obtain ⟨_,⟨x,rfl⟩,H⟩ := hb
    exact ⟨x,H⟩
  choose rep hRep using hrep
  obtain ⟨raw,word,hi,hr,hfirst,hconcat⟩ := synchronized_family rec reset d k n hlook hreset
    (fun b : B => b.1) Subtype.val_injective rep hRep
  let m (i : B) := Real.toNNReal (a₀ * L (List.ofFn i.1))
  have hmi (i : B) : (m i : ℝ) = a₀*L (List.ofFn i.1) :=
    Real.coe_toNNReal _ (mul_nonneg hapos.le (hL _).1.le)
  refine ⟨n,raw,word,m,hi,hr,hconcat,?_,?_,?_,?_⟩
  · intro i; exact_mod_cast (show (0 : ℝ) < m i by rw [hmi]; exact mul_pos hapos (hL _).1)
  · intro i; exact_mod_cast (show (m i : ℝ) ≤ 1 by rw [hmi]; exact (mul_le_mul_of_nonneg_right hal (hL _).1.le).trans (by simpa using (hL _).2))
  · have hsum : (∑ i : B, L (List.ofFn i.1) ^ (u : ℝ)) = Z n := by
      rw [show Z n = ∑ w ∈ W, L (List.ofFn w) ^ (u : ℝ) from part_eq_sum_prefixes _ _ _]
      exact Finset.sum_coe_sort W (fun w => L (List.ofFn w) ^ (u : ℝ))
    have H : 1 < a₀^(u : ℝ)*Z n := by
      have ha' : 0 < a₀^(u : ℝ) := Real.rpow_pos_of_pos hapos _
      simpa only [mul_comm (Z n) (a₀^(u : ℝ))] using (inv_lt_iff_one_lt_mul₀ ha').mp hn
    exact_mod_cast (show (1:ℝ) < ∑ i : B, ((m i : ℝ) ^ (u : ℝ)) by
      simp_rw [hmi,Real.mul_rpow hapos.le (hL _).1.le, ← Finset.mul_sum, hsum]
      exact H)
  · have hd (i : B) (x : I) : (m i : ℝ) < |derivWithin (wordMap (f z₀) (List.ofFn (word i))) I x| := by
      obtain ⟨w,hlen,hw⟩ := block_split (word i) i.1 (hfirst i)
      rw [hw,hmi]
      have H := padded_derivative_lower (hf z₀) hDpos hc.le hlow hdis (List.ofFn i.1) w x.2
      rw [hlen] at H
      apply lt_of_lt_of_le _ H
      change c^(2*k+1)/(2*D) * L (List.ofFn i.1) < L (List.ofFn i.1)/D*c^(2*k+1)
      have hpositive : 0 < L (List.ofFn i.1)*c^(2*k+1)/D := div_pos (mul_pos (hL _).1 (pow_pos hc _)) hDpos
      calc
        _ = (L (List.ofFn i.1)*c^(2*k+1)/D)/2 := by ring
        _ < L (List.ofFn i.1)*c^(2*k+1)/D := half_lt_self hpositive
        _ = _ := by ring
    have H := uniform_word_margin (fun i : B => fun q : Θ × I =>
      |derivWithin (wordMap (f q.1) (List.ofFn (word i))) I q.2|)
      (fun i => (continuous_word_derivative f hf hval hder (List.ofFn (word i))).2.abs) z₀
      (fun i => (m i : ℝ)) hd
    filter_upwards [H] with z hz i x hx y hy
    rw [blockEval_wordMap,blockEval_wordMap]
    obtain ⟨v,hv,hsec⟩ := IntervalGeometry.secant (IntervalGeometry.word_contDiffOn (hf z) _) hx hy
    have Hreal : (m i : ℝ)*|x-y| ≤ |wordMap (f z) (List.ofFn (word i)) x - wordMap (f z) (List.ofFn (word i)) y| :=
      hsec ▸ mul_le_mul_of_nonneg_right (hz i ⟨v,hv⟩).le (abs_nonneg _)
    simpa only [edist_dist,Real.dist_eq,ENNReal.ofReal_mul (m i).coe_nonneg,ENNReal.ofReal_coe_nnreal]
      using ENNReal.ofReal_le_ofReal Hreal


end SmoothDimensionDrop.BlockGeometry
