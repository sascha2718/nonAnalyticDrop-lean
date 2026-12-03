module

public import SmoothDimensionDrop.ExtensionGeometry
public import SmoothDimensionDrop.Cutoffs

@[expose] public section

/-! Uniform perturbations preserve coding points up to δ/(1−b). Applied to a
summable sequence of smooth translations, this identifies the derivative on
the limiting attractor. -/

namespace SmoothDimensionDrop.PerturbationLimit

open Set Filter Topology Metric
open scoped ENNReal ContDiff

variable {ι : Type*} {f g : ι → ℝ → ℝ}

/-- One-sided Hausdorff estimate for two interval attractors. The contraction
bound is only needed for the reference family. -/
theorem infDist_le {K L : Set ℝ} (hK : IsAttractor f K) (hL : IsAttractor g L)
    {b δ : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1)
    (hlip : ∀ i x, x ∈ I → ∀ y ∈ I, dist (f i x) (f i y) ≤ b * dist x y)
    (hδ : ∀ i x, x ∈ I → dist (g i x) (f i x) ≤ δ) :
    ∀ x ∈ L, infDist x K ≤ δ / (1-b) := by
  obtain ⟨x,hx,hmax⟩ := hL.isCompact.exists_isMaxOn hL.nonempty (continuous_infDist_pt K).continuousOn
  have H := hx
  rw [hL.eq_iUnion] at H
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp H
  obtain ⟨z,hz,he⟩ := hK.isCompact.exists_infDist_eq_dist hK.nonempty y
  have hdist : infDist (g i y) K ≤ δ + b * infDist (g i y) K := calc
    _ ≤ dist (g i y) (f i z) := infDist_le_dist_of_mem (hK.wordMap_mem [i] hz)
    _ ≤ dist (g i y) (f i y) + dist (f i y) (f i z) := dist_triangle _ _ _
    _ ≤ δ + b * dist y z := add_le_add (hδ i y (hL.subset_I hy)) (hlip i y (hL.subset_I hy) z (hK.subset_I hz))
    _ ≤ _ := by rw [← he]; exact add_le_add_right (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax y hy) hb) _
  intro w hw
  apply (isMaxOn_iff.mp hmax w hw).trans
  exact (le_div_iff₀ (sub_pos.mpr hb₁)).mpr (by linarith)

/-- If the finite-stage derivatives equal r on their own attractors, the limit
has the same derivative on its attractor. -/
theorem derivative_on_limit {G : ℕ → ι → ℝ → ℝ} {K : Set ℝ} {S : ℕ → Set ℝ}
    (hK : IsAttractor g K) (hS : ∀ n, IsAttractor (G n) (S n)) {b α B : ℝ}
    (hb : 0 ≤ b) (hb₁ : b < 1) (hα : 0 < α) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (hlip : ∀ n i x, x ∈ I → ∀ y ∈ I, dist (G n i x) (G n i y) ≤ b * dist x y)
    (hδ : ∀ n i x, x ∈ I → dist (g i x) (G n i x) ≤ δ n)
    (i : ι) (r : ℝ) (hd : ∀ x ∈ I, Tendsto (fun n => derivWithin (G n i) I x) atTop (𝓝 (derivWithin (g i) I x)))
    (hholder : ∀ n x, x ∈ I → ∀ y ∈ I, |derivWithin (G n i) I x - derivWithin (G n i) I y| ≤ B * dist x y ^ α)
    (hr : ∀ n y, y ∈ S n → derivWithin (G n i) I y = r) : ∀ x ∈ K, derivWithin (g i) I x = r := by
  intro x hx
  choose y hy he using fun n => (hS n).isCompact.exists_infDist_eq_dist (hS n).nonempty x
  have hdxy : Tendsto (fun n => dist x (y n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => (he n) ▸ infDist_le (hS n) hK hb hb₁ (hlip n) (hδ n) x hx)
    simpa using hlim.div_const (1-b)
  have hpow : Tendsto (fun n => dist x (y n)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using hdxy.rpow_const (Or.inr hα.le)
  have hz : Tendsto (fun n => |derivWithin (G n i) I x-r|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _)
      (fun n => show |derivWithin (G n i) I x-r| ≤ B * dist x (y n)^α from
        hr n _ (hy n) ▸ hholder n x (hK.subset_I hx) _ ((hS n).subset_I (hy n)))
    simpa using hpow.const_mul B
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((hd x (hK.subset_I hx)).sub_const r).abs hz))

end SmoothDimensionDrop.PerturbationLimit
