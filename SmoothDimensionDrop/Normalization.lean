module

public import SmoothDimensionDrop.IntervalGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Transfer operators and the geometric pressure

The transfer identities below allow either orientation and use derivatives within
the closed interval, including at its endpoints.
-/

namespace SmoothDimensionDrop.Normalization

open Filter Set Topology

variable {ι : Type*} [Fintype ι]

/-- The transfer operator with a given family of signed derivative weights. -/
noncomputable def transfer {X : Type*} (f : ι → X → X) (d : ι → X → ℝ)
    (q : ℝ) (h : X → ℝ) (x : X) : ℝ :=
  ∑ i, |d i x| ^ q * h (f i x)

/-- The derivative weight of a word, in the outermost-first convention. -/
def wordDerivative (f d : ι → ℝ → ℝ) : List ι → ℝ → ℝ
  | [], _ => 1
  | i :: w, x => d i (wordMap f w x) * wordDerivative f d w x

omit [Fintype ι] in
theorem word_mapsTo {f : ι → ℝ → ℝ} {K : Set ℝ} (hf : ∀ i, MapsTo (f i) K K)
    (w : List ι) : MapsTo (wordMap f w) K K := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (hf i).comp ih

omit [Fintype ι] in
theorem hasDerivWithinAt_word {f d : ι → ℝ → ℝ} (hf : ∀ i, MapsTo (f i) I I)
    (hd : ∀ i, ∀ x ∈ I, HasDerivWithinAt (f i) (d i x) I x)
    (w : List ι) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (wordMap f w) (wordDerivative f d w x) I x := by
  induction w with
  | nil => exact (hasDerivAt_id x).hasDerivWithinAt
  | cons i w ih =>
    exact (hd i _ (word_mapsTo hf w hx)).comp x ih (word_mapsTo hf w)

/-- Summing over all words iterates a transfer eigenvalue exactly. -/
theorem sum_word_eigenfunction {f d : ι → ℝ → ℝ} {K : Set ℝ} {q lam : ℝ} {h : ℝ → ℝ}
    (hf : ∀ i, MapsTo (f i) K K)
    (he : ∀ y ∈ K, transfer f d q h y = lam * h y)
    (n : ℕ) {x : ℝ} (hx : x ∈ K) :
    (∑ w : Fin n → ι, |wordDerivative f d (List.ofFn w) x| ^ q *
      h (wordMap f (List.ofFn w) x)) = lam ^ n * h x := by
  classical
  induction n with
  | zero => simp [wordDerivative, wordMap]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp]
    simp only [Fintype.sum_prod_type]
    change (∑ i : ι, ∑ w : Fin n → ι,
      |wordDerivative f d (List.ofFn (Fin.cons i w)) x| ^ q *
        h (wordMap f (List.ofFn (Fin.cons i w)) x)) = _
    simp only [List.ofFn_cons, wordDerivative, wordMap_cons, Function.comp_apply,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [Finset.sum_comm]
    calc
      _ = ∑ w : Fin n → ι, |wordDerivative f d (List.ofFn w) x| ^ q *
            transfer f d q h (wordMap f (List.ofFn w) x) := by
        apply Finset.sum_congr rfl; intro w _
        simp only [transfer, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = lam * (lam ^ n * h x) := by
        rw [← ih, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        rw [he _ (word_mapsTo hf _ hx)]; ring
      _ = _ := by ring

/-- The logarithmic growth rate of a partition sum comparable to an exponential. -/
theorem log_growth_of_bounds {Z : ℕ → ℝ} {lam a b : ℝ} (he : 0 < lam)
    (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ n, a * lam ^ n ≤ Z n) (hhi : ∀ n, Z n ≤ b * lam ^ n) :
    Tendsto (fun n : ℕ => Real.log (Z n) / n) atTop (𝓝 (Real.log lam)) := by
  have hlim (c : ℝ) : Tendsto (fun n : ℕ => c / n + Real.log lam) atTop (𝓝 (Real.log lam)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).add_const (Real.log lam)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (Real.log a)) (hlim (Real.log b))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.log_le_log (mul_pos ha (pow_pos he _)) (hlo n)
    rw [Real.log_mul ha.ne' (pow_pos he _).ne', Real.log_pow] at h
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.log_le_log ((mul_pos ha (pow_pos he _)).trans_le (hlo n)) (hhi n)
    rw [Real.log_mul hb.ne' (pow_pos he _).ne', Real.log_pow] at h
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    linarith

/-- The geometric partition sum has pressure log lam when the positive eigenfunction
is bounded above and below and word norms satisfy bounded distortion at one point. -/
theorem pressure_of_transfer {f d : ι → ℝ → ℝ} {K : Set ℝ} {q lam m B C : ℝ}
    {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ K) (hf : ∀ i, MapsTo (f i) K K)
    (he : ∀ y ∈ K, transfer f d q h y = lam * h y)
    (hlam : 0 < lam) (hm : 0 < m) (hB : 0 < B) (hC : 0 < C) (hq : 0 ≤ q)
    (hh : ∀ y ∈ K, m ≤ h y ∧ h y ≤ B) (L : List ι → ℝ)
    (hL : ∀ w, |wordDerivative f d w x| ≤ L w ∧ L w ≤ C * |wordDerivative f d w x|) :
    Tendsto (fun n : ℕ => Real.log (∑ w : Fin n → ι, L (List.ofFn w) ^ q) / n)
      atTop (𝓝 (Real.log lam)) := by
  have hhx := hm.trans_le (hh x hx).1
  apply log_growth_of_bounds hlam (div_pos hhx hB)
    (mul_pos (Real.rpow_pos_of_pos hC q) (div_pos hhx hm))
  · intro n
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm (h x), ← sum_word_eigenfunction hf he n hx,
      Finset.sum_mul]
    apply Finset.sum_le_sum; intro w _
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hL _).1 hq)
      (hh _ (word_mapsTo hf _ hx)).2 (hm.trans_le (hh _ (word_mapsTo hf _ hx)).1).le
      (Real.rpow_nonneg ((abs_nonneg _).trans (hL _).1) _)
  · intro n
    rw [show C ^ q * (h x / m) * lam ^ n = C ^ q * (lam ^ n * h x) / m by ring,
      le_div_iff₀ hm, ← sum_word_eigenfunction hf he n hx, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum; intro w _
    calc
      _ ≤ (C * |wordDerivative f d (List.ofFn w) x|) ^ q * h (wordMap f (List.ofFn w) x) :=
        mul_le_mul (Real.rpow_le_rpow ((abs_nonneg _).trans (hL _).1) (hL _).2 hq)
          (hh _ (word_mapsTo hf _ hx)).1 hm.le (by positivity)
      _ = _ := by rw [Real.mul_rpow hC.le (abs_nonneg _)]; ring

/-- The new ratio tends to zero while its total weight at a smaller exponent tends
to infinity. In particular all the strict size conditions can be imposed at once. -/
theorem exists_multiplicity {ρ t T δ η : ℝ} (hρ : ρ < 1) (ht : 0 < t) (htT : t < T)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ r : ℝ, 0 < r ∧ r < δ ∧ r ^ t < η ∧
      ρ + M * r ^ T = 1 ∧ 1 < ((M : ℝ) + 1) * r ^ t := by
  let A := 1 - ρ
  have hA : 0 < A := sub_pos.mpr hρ
  have hT := ht.trans htT
  let r (n : ℕ) := (A / (n : ℝ)) ^ T⁻¹
  have hbase : Tendsto (fun n : ℕ => A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat A
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, Real.zero_rpow (inv_pos.mpr hT).ne'] using hbase.rpow_const (p := T⁻¹)
      (Or.inr (inv_pos.mpr hT).le)
  have hrt : Tendsto (fun n => (r n) ^ t) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ht.ne'] using hr.rpow_const (p := t) (Or.inr ht.le)
  have hgap : 0 < T - t := sub_pos.mpr htT
  have hsmall : Tendsto (fun n => (r n) ^ (T - t)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hgap.ne'] using hr.rpow_const (p := T - t) (Or.inr hgap.le)
  obtain ⟨M, hM, h1, h2, h3⟩ := ((eventually_ge_atTop 2).and
    ((hr.eventually_lt_const hδ).and ((hrt.eventually_lt_const hη).and
      (hsmall.eventually_lt_const hA)))).exists
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrpos : 0 < r M := Real.rpow_pos_of_pos (div_pos hA hM') _
  have he : (M : ℝ) * r M ^ T = A := by
    dsimp only [r]
    rw [Real.rpow_inv_rpow (div_pos hA hM').le hT.ne']
    field_simp
  refine ⟨M, hM, r M, hrpos, h1, h2, by rw [he]; dsimp [A]; ring, ?_⟩
  have h3' : (r M) ^ (T-t) < ((M : ℝ) * (r M) ^ t) * (r M) ^ (T-t) := by
    rw [mul_assoc, ← Real.rpow_add hrpos, show t + (T - t) = T by ring, he]
    exact h3
  have hmain : 1 < (M : ℝ) * (r M) ^ t := by
    apply (mul_lt_mul_iff_of_pos_right (Real.rpow_pos_of_pos hrpos (T-t))).mp
    simpa using h3'
  nlinarith [Real.rpow_pos_of_pos hrpos t]

/-- A positive eigenfunction from uniformly bounded normalized transfer iterates.
The multiplicative oscillation bound passes to the eigenfunction. The proof takes
a pointwise cluster point of the Cesàro averages in a product of compact intervals. -/
theorem eigenfunction_of_bounded_iterates {X : Type*} (f : ι → X → X)
    (d : ι → X → ℝ) (q : ℝ) {lam m B : ℝ} (v : ℕ → X → ℝ) (R : X → X → ℝ)
    (hb : ∀ n x, v n x ∈ Icc m B)
    (hr : ∀ n x y, v n x ≤ R x y * v n y)
    (hstep : ∀ n x, transfer f d q (v n) x = lam * v (n+1) x) :
    ∃ h : X → ℝ, (∀ x, h x ∈ Icc m B) ∧ (∀ x y, h x ≤ R x y * h y) ∧
      ∀ x, transfer f d q h x = lam * h x := by
  classical
  let avg (n : ℕ) (x : X) := (∑ k ∈ Finset.range n, v k x) / (n : ℝ)
  have havg (n : ℕ) (hn : 0 < n) (x : X) : avg n x ∈ Icc m B := by
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    constructor
    · apply (le_div_iff₀ hnr).mpr
      simpa [mul_comm] using
        (Finset.sum_le_sum (s := Finset.range n) (fun k _ => (hb k x).1))
    · apply (div_le_iff₀ hnr).mpr
      simpa [mul_comm] using
        (Finset.sum_le_sum (s := Finset.range n) (fun k _ => (hb k x).2))
  have hmem : ∀ᶠ n : ℕ in atTop, ∀ x, avg n x ∈ Icc m B := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact havg n hn
  obtain ⟨h, hbnd, hcl⟩ := (isCompact_pi_infinite (fun _ : X => isCompact_Icc (a := m) (b := B))).exists_mapClusterPt
    (u := avg) (le_principal_iff.mpr hmem)
  obtain ⟨U, hU, hconv⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  refine ⟨h, hbnd, ?_, ?_⟩
  · intro x y
    apply le_of_tendsto_of_tendsto (hconv.apply_nhds x) ((hconv.apply_nhds y).const_mul (R x y))
    apply Filter.Eventually.of_forall
    intro n
    dsimp [avg]
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => hr k x y) n.cast_nonneg
  · intro x
    have heq (n : ℕ) :
        transfer f d q (avg n) x - lam * avg n x = lam * ((v n x - v 0 x) / n) := by
      simp only [transfer, avg]
      simp_rw [← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hs (k : ℕ) : (∑ i, |d i x| ^ q * v k (f i x)) = lam * v (k+1) x :=
        hstep k x
      simp_rw [hs]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => v k x)]
    have hzero : Tendsto (fun n : ℕ => (v n x - v 0 x) / (n : ℝ)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_div_atTop_nhds_zero_nat (m - v 0 x))
        (tendsto_const_div_atTop_nhds_zero_nat (B - v 0 x))
      · exact .of_forall fun n => div_le_div_of_nonneg_right (sub_le_sub_right (hb n x).1 _) n.cast_nonneg
      · exact .of_forall fun n => div_le_div_of_nonneg_right (sub_le_sub_right (hb n x).2 _) n.cast_nonneg
    have htrans : Tendsto (fun n => transfer f d q (avg n) x) (U : Filter ℕ)
        (𝓝 (transfer f d q h x)) :=
      tendsto_finsetSum _ fun i _ => (hconv.apply_nhds (f i x)).const_mul _
    have hleft := htrans.sub ((hconv.apply_nhds x).const_mul lam)
    have hright := ((hzero.mono_left hU).const_mul lam)
    have hz : transfer f d q h x - lam * h x = lam * 0 := by
      exact tendsto_nhds_unique (hleft.congr heq) hright
    linarith

/-- An almost additive real sequence stays a bounded distance from a linear one. -/
theorem exists_slope_of_bounded_defect (a : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h0 : a 0 = 0) (ha : ∀ k n, |a (k+n) - (a k + a n)| ≤ E) :
    ∃ p : ℝ, ∀ n : ℕ, |a n - n * p| ≤ E := by
  have hm (k n : ℕ) : |a (k*n) - k * a n| ≤ k * E := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      calc
        _ = |(a (k*n+n) - (a (k*n) + a n)) + (a (k*n) - k * a n)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (ha (k*n) n) ih).trans_eq (by ring))
  let S := (fun n : ℕ => (a n - E) / n) '' Ici 1
  have hcross {m n : ℕ} (hm' : 0 < m) (hn' : 0 < n) :
      (a m - E) / m ≤ (a n + E) / n := by
    have hl := (abs_le.mp (hm n m)).1
    have hu := (abs_le.mp (hm m n)).2
    rw [Nat.mul_comm n m] at hl
    rw [div_le_div_iff₀ (by exact_mod_cast hm') (by exact_mod_cast hn')]
    linarith
  have hupper {n : ℕ} (hn : 0 < n) : (a n + E) / n ∈ upperBounds S := by
    rintro _ ⟨m, hm, rfl⟩
    exact hcross (by change 1 ≤ m at hm; omega) hn
  have hne : S.Nonempty := ⟨_, 1, (show 1 ≤ 1 by decide), rfl⟩
  refine ⟨sSup S, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [h0] using hE
  have hp := csSup_le hne (hupper hn)
  have hq := le_csSup (show BddAbove S from ⟨_, hupper (n := 1) (by decide)⟩)
    (show (a n - E) / n ∈ S from ⟨n, (show 1 ≤ n by omega), rfl⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hn').mp hp],
    by linarith [(div_le_iff₀ hn').mp hq]⟩

/-- Uniform one-step multiplicative oscillation produces a positive eigenfunction.
For a conformal IFS the choice of R is the exponential of a Hölder modulus. -/
theorem exists_transfer_eigenfunction [Nonempty ι] {X : Type*} (o : X)
    (f : ι → X → X) (d : ι → X → ℝ) (q : ℝ) (hd : ∀ i x, d i x ≠ 0)
    (R : X → X → ℝ) {C : ℝ} (hR : ∀ x y, 1 ≤ R x y ∧ R x y ≤ C)
    (hcone : ∀ i x y, |d i x| ^ q * R (f i x) (f i y) ≤ R x y * |d i y| ^ q) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ h : X → ℝ, (∀ x, 0 < h x) ∧
      (∀ x y, h x ≤ R x y * h y) ∧ ∀ x, transfer f d q h x = lam * h x := by
  classical
  let A := transfer f d q
  let v (n : ℕ) := A^[n] (fun _ => (1 : ℝ))
  have h0 (x : X) : v 0 x = 1 := rfl
  have hsucc (n : ℕ) (x : X) : v (n+1) x = ∑ i, |d i x| ^ q * v n (f i x) := by
    simp only [v, Function.iterate_succ_apply', A, transfer]
  have hpos (n : ℕ) (x : X) : 0 < v n x := by
    induction n generalizing x with
    | zero => simp [h0]
    | succ n ih =>
      rw [hsucc]
      exact Finset.sum_pos (fun i _ => mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hd _ _)) _) (ih _))
        Finset.univ_nonempty
  have hosc (n : ℕ) (x y : X) : v n x ≤ R x y * v n y := by
    induction n generalizing x y with
    | zero => simpa [h0] using (hR x y).1
    | succ n ih =>
      rw [hsucc, hsucc, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      calc
        _ ≤ |d i x| ^ q * (R (f i x) (f i y) * v n (f i y)) :=
          mul_le_mul_of_nonneg_left (ih _ _) (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcone i x y) (hpos _ _).le
  have hC1 : 1 ≤ C := (hR o o).1.trans (hR o o).2
  have hC : 0 < C := one_pos.trans_le hC1
  have hdist (n : ℕ) (x y : X) : v n x ≤ C * v n y :=
    (hosc n x y).trans (mul_le_mul_of_nonneg_right (hR x y).2 (hpos _ _).le)
  have hsem (m n : ℕ) (x : X) :
      v n o / C * v m x ≤ v (m+n) x ∧ v (m+n) x ≤ (C * v n o) * v m x := by
    induction m generalizing x with
    | zero =>
      simp only [Nat.zero_add, h0, mul_one]
      exact ⟨(div_le_iff₀ hC).mpr (by simpa [mul_comm] using hdist n o x), hdist n x o⟩
    | succ m ih =>
      rw [Nat.succ_add, hsucc, hsucc, Finset.mul_sum, Finset.mul_sum]
      constructor
      · apply Finset.sum_le_sum; intro i _
        have h := mul_le_mul_of_nonneg_left (ih (f i x)).1 (Real.rpow_nonneg (abs_nonneg (d i x)) q)
        simpa only [mul_left_comm] using h
      · apply Finset.sum_le_sum; intro i _
        have h := mul_le_mul_of_nonneg_left (ih (f i x)).2 (Real.rpow_nonneg (abs_nonneg (d i x)) q)
        simpa only [mul_left_comm] using h
  let a (n : ℕ) := Real.log (v n o)
  have hdef (m n : ℕ) : |a (m+n) - (a m + a n)| ≤ Real.log C := by
    obtain ⟨l, u⟩ := hsem m n o
    have l' := Real.log_le_log (mul_pos (div_pos (hpos _ _) hC) (hpos _ _)) l
    have u' := Real.log_le_log (hpos _ _) u
    rw [Real.log_mul (div_pos (hpos _ _) hC).ne' (hpos _ _).ne',
      Real.log_div (hpos _ _).ne' hC.ne'] at l'
    rw [Real.log_mul (mul_pos hC (hpos _ _)).ne' (hpos _ _).ne',
      Real.log_mul hC.ne' (hpos _ _).ne'] at u'
    dsimp [a]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨p, hp⟩ := exists_slope_of_bounded_defect a (Real.log_nonneg hC1) (by simp [a, h0]) hdef
  let lam := Real.exp p
  let u (n : ℕ) (x : X) := v n x / lam ^ n
  have hul (n : ℕ) (x : X) : |Real.log (u n x)| ≤ 2 * Real.log C := by
    have lo := Real.log_le_log (hpos n o) (hdist n o x)
    have hi := Real.log_le_log (hpos n x) (hdist n x o)
    rw [Real.log_mul hC.ne' (hpos _ _).ne'] at lo hi
    have hh := abs_le.mp (hp n)
    dsimp only [a] at hh
    rw [show Real.log (u n x) = Real.log (v n x) - n * p by
      dsimp only [u]
      rw [Real.log_div (hpos _ _).ne' (pow_pos (Real.exp_pos _) _).ne', Real.log_pow,
        show Real.log lam = p from Real.log_exp _]]
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hbound (n : ℕ) (x : X) : u n x ∈ Icc (Real.exp (-(2*Real.log C))) (Real.exp (2*Real.log C)) := by
    have h := abs_le.mp (hul n x)
    have hp' : 0 < u n x := div_pos (hpos _ _) (pow_pos (Real.exp_pos _) _)
    exact ⟨(Real.exp_le_exp.mpr h.1).trans_eq (Real.exp_log hp'),
      (Real.exp_log hp').symm.trans_le (Real.exp_le_exp.mpr h.2)⟩
  have hur (n : ℕ) (x y : X) : u n x ≤ R x y * u n y := by
    dsimp only [u]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hosc _ _ _) (pow_pos (Real.exp_pos _) _).le
  have hustep (n : ℕ) (x : X) : transfer f d q (u n) x = lam * u (n+1) x := by
    simp only [transfer, u, ← mul_div_assoc, ← Finset.sum_div, ← hsucc, pow_succ]
    field_simp [show lam ≠ 0 from (Real.exp_pos _).ne']
  obtain ⟨h, hb, hr, he⟩ := eigenfunction_of_bounded_iterates f d q u R hbound hur hustep
  exact ⟨lam, Real.exp_pos _, h, fun x => (Real.exp_pos _).trans_le (hb x).1, hr, he⟩

/-- The positive transfer eigenfunction for a regular interval IFS. The inequality
for its logarithm records the Hölder exponent right up to both endpoints. -/
theorem regular_eigenfunction [Nonempty ι] {f : ι → ℝ → ℝ} {α q : ℝ}
    (hα : 0 < α) (hq : 0 < q) (hf : ∀ i, RegularBranch α (f i)) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ h : ℝ → ℝ, (∀ x, 0 < h x) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ I, ∀ y ∈ I,
        |Real.log (h x) - Real.log (h y)| ≤ L * |x-y| ^ α) ∧
      ∀ x ∈ I, transfer f (fun i => derivWithin (f i) I) q h x = lam * h x := by
  obtain ⟨_,b,A,_,hb,hb1,hA,hfb,_,hder⟩ := IntervalGeometry.generator_bounds hf
  let L := A*q/(1-b^α)
  have hden := sub_pos.mpr (Real.rpow_lt_one hb hb1 hα)
  have hL : 0 ≤ L := div_nonneg (mul_nonneg hA hq.le) hden.le
  have hsum : A*q + L*b^α = L := by
    have he : L*(1-b^α) = A*q := div_mul_cancel₀ _ hden.ne'
    linarith
  let F (i : ι) (x : I) : I := ⟨f i x, (hf i).1 x.2⟩
  let d (i : ι) (x : I) := derivWithin (f i) I x
  let R (x y : I) := Real.exp (L * |(x:ℝ)-y|^α)
  have hR (x y : I) : 1 ≤ R x y ∧ R x y ≤ Real.exp L := by
    have hxy : |(x:ℝ)-y| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [x.2.2,y.2.1], by linarith [x.2.1,y.2.2]⟩
    refine ⟨Real.one_le_exp (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)), Real.exp_le_exp.mpr ?_⟩
    simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy hα.le) hL
  have hc (i : ι) (x y : I) :
      |d i x| ^ q * R (F i x) (F i y) ≤ R x y * |d i y| ^ q := by
    have hlip := (IntervalGeometry.lip_bound (hf i).2.1 x.2 y.2).trans
      (mul_le_mul_of_nonneg_right (hfb i) (abs_nonneg _))
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hlip hα.le
    rw [Real.mul_rpow hb (abs_nonneg _)] at hpow
    have he : A * |(x:ℝ)-y| ^ α * q + L * |f i x-f i y| ^ α ≤ L * |(x:ℝ)-y| ^ α := by
      calc _ ≤ A * |(x:ℝ)-y| ^ α * q + L * (b^α * |(x:ℝ)-y|^α) := by gcongr
           _ = (A*q+L*b^α) * |(x:ℝ)-y| ^ α := by ring
           _ = _ := by rw [hsum]
    have hweight := Real.rpow_le_rpow (abs_nonneg _) (hder i x x.2 y y.2) hq.le
    rw [Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul] at hweight
    calc _ ≤ (Real.exp (A * |(x:ℝ)-y| ^ α * q) * |d i y|^q) * R (F i x) (F i y) :=
          mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le
         _ = Real.exp (A * |(x:ℝ)-y| ^ α * q + L * |f i x-f i y| ^ α) * |d i y|^q := by
            rw [Real.exp_add]; dsimp [R,F]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
           (Real.rpow_nonneg (abs_nonneg _) _)
  let o : I := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨lam,hlam,h,hpos,hosc,he⟩ := exists_transfer_eigenfunction o F d q
    (fun i x => (hf i).2.2.1 x x.2) R hR hc
  let H (x : ℝ) := h (projIcc 0 1 zero_le_one x)
  have hH {x : ℝ} (hx : x ∈ I) : H x = h ⟨x,hx⟩ := by
    dsimp [H]; rw [projIcc_of_mem _ hx]
  refine ⟨lam,hlam,H,fun x => hpos _,⟨L,hL,?_⟩,?_⟩
  · have hlog (x y : I) : Real.log (h x) - Real.log (h y) ≤ L*|(x:ℝ)-y|^α := by
      have h := Real.log_le_log (hpos x) (hosc x y)
      rw [Real.log_mul (Real.exp_pos _).ne' (hpos _).ne', show Real.log (R x y) = _ from Real.log_exp _] at h
      linarith
    intro x hx y hy
    rw [hH hx,hH hy]
    apply abs_le.mpr
    refine ⟨?_,hlog ⟨x,hx⟩ ⟨y,hy⟩⟩
    have := hlog ⟨y,hy⟩ ⟨x,hx⟩
    dsimp only at this
    rw [abs_sub_comm y x] at this
    linarith
  · intro x hx
    rw [hH hx, ← he ⟨x,hx⟩]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH ((hf i).1 hx)]

/-- A positive function with Hölder continuous logarithm on `I` is continuous on `I`. -/
theorem continuousOn_of_log_holder {h : ℝ → ℝ} {α L : ℝ} (hα : 0 < α)
    (hp : ∀ x, 0 < h x) (hh : ∀ x ∈ I, ∀ y ∈ I,
      |Real.log (h x)-Real.log (h y)| ≤ L*|x-y|^α) : ContinuousOn h I := by
  intro x hx
  have ha : Tendsto (fun y : ℝ => |y-x|) (𝓝[I] x) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ => |y-x|) := (continuous_id.sub continuous_const).abs
    simpa using (hcont.continuousWithinAt (x := x) (s := I)).tendsto
  have hu : Tendsto (fun y : ℝ => L*|y-x|^α) (𝓝[I] x) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using (ha.rpow_const (p := α) (Or.inr hα.le)).const_mul L
  have hv : Tendsto (fun y => Real.log (h y)) (𝓝[I] x) (𝓝 (Real.log (h x))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => abs_nonneg _) ((show ∀ᶠ y in 𝓝[I] x, y ∈ I from self_mem_nhdsWithin).mono fun y hy => hh y hy x hx)
  change Tendsto h (𝓝[I] x) (𝓝 (h x))
  simpa [Real.exp_log (hp _)] using hv.rexp

end SmoothDimensionDrop.Normalization
