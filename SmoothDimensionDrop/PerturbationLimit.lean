module

public import SmoothDimensionDrop.DimensionStability

@[expose] public section

/-! The attractor of a regular system lies within `δ/(1-b)` of the attractor of every
system `δ`-close to it. Applied to a convergent sequence of systems, this identifies a
derivative on the limiting attractor. -/

namespace SmoothDimensionDrop.PerturbationLimit

open Set Filter Topology Metric

/-- If the derivatives of `Φ n` equal `r` on the attractors of systems converging to a
regular system, and converge uniformly on `I` to the continuous derivative of `φ`, then
the derivative of `φ` equals `r` on the limiting attractor. -/
theorem derivative_on_limit {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℝ → ℝ} {G : ℕ → ι → ℝ → ℝ} {K : Set ℝ} {S : ℕ → Set ℝ}
    (hg : ∀ i, RegularBranch 1 (g i)) (hK : IsAttractor g K) (hS : ∀ n, IsAttractor (G n) (S n))
    {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) (hδ : ∀ n, DimensionStability.Within g (G n) (δ n))
    {φ : ℝ → ℝ} {Φ : ℕ → ℝ → ℝ} (hφ : ContinuousOn (derivWithin φ I) I)
    (hΦ : ∀ n x, x ∈ I → |derivWithin φ I x-derivWithin (Φ n) I x| ≤ δ n) {r : ℝ}
    (hr : ∀ n y, y ∈ S n → derivWithin (Φ n) I y = r) : ∀ x ∈ K, derivWithin φ I x = r := by
  obtain ⟨_,b,_,hb,hb₁,hLip,_⟩ := IntervalGeometry.generator_bounds fun i => (hg i).c1Branch
  have hclose (n : ℕ) : ∀ x ∈ K, infDist x (S n) ≤ δ n/(1-b) := by
    obtain ⟨x,hx,hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
      (continuous_infDist_pt (S n)).continuousOn
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp (hK.eq_iUnion ▸ hx)
    obtain ⟨z,hz,he⟩ := (hS n).isCompact.exists_infDist_eq_dist (hS n).nonempty y
    have hzI := (hS n).subset_I hz
    have h : infDist (g i y) (S n) ≤ b*infDist (g i y) (S n)+δ n := calc
      _ ≤ dist (g i y) (G n i z) := infDist_le_dist_of_mem ((hS n).wordMap_mem [i] hz)
      _ ≤ dist (g i y) (g i z)+dist (g i z) (G n i z) := dist_triangle _ _ _
      _ ≤ b*dist y z+δ n := by
        rw [Real.dist_eq,Real.dist_eq,Real.dist_eq]
        exact add_le_add ((IntervalGeometry.lip_bound (hg i).2.1 (hK.subset_I hy) hzI).trans
          (mul_le_mul_of_nonneg_right (hLip i) (abs_nonneg _))) (hδ n i z hzI).1
      _ ≤ _ := by rw [← he]; gcongr; exact isMaxOn_iff.mp hmax y hy
    exact fun w hw => (isMaxOn_iff.mp hmax w hw).trans
      ((le_div_iff₀ (sub_pos.mpr hb₁)).mpr (by linarith))
  intro x hx
  choose y hy he using fun n => (hS n).isCompact.exists_infDist_eq_dist (hS n).nonempty x
  have hyI (n : ℕ) := (hS n).subset_I (hy n)
  have hxy : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => show _ ≤ δ n/(1-b) by rw [dist_comm,← he]; exact hclose n x hx)
      (by simpa using hlim.div_const (1-b))
  refine tendsto_nhds_unique ((hφ x (hK.subset_I hx)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxy,.of_forall hyI⟩)) (tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim)
  rw [Function.comp_apply,Real.dist_eq,← hr n _ (hy n)]
  exact hΦ n _ (hyI n)

end SmoothDimensionDrop.PerturbationLimit
