module

public import SmoothDimensionDrop.FiniteStage
public import SmoothDimensionDrop.RecordedCovers
public import SmoothDimensionDrop.RecordedMarking

@[expose] public section

/-! # Applying the finite marking lemma to an interval stage -/

namespace SmoothDimensionDrop.FiniteStage

open Filter Topology BlockGeometry RecordedStage

variable {C : Type*} [Fintype C] {t r : ℝ}

theorem Stage.choose_marks (S : Stage C t r) {u : ℝ} (hu : 0<u) (hut : u<t) (ht1 : t<1)
    (hr : 0<r) (hr12 : r<1/12) (hfull : 1 < ((Fintype.card C:ℝ)+2)*r^t)
    (x₀ : S.model.attractor)
    (hx : ∀ q : List (Letter C), q ≠ [] → wordMap S.model.raw q x₀ ≠ x₀) :
    ∃ Sg : Stage C t r, Sg.model.raw = S.model.raw ∧ Sg.model.mark x₀ ≠ none ∧
      ∃ q : ℝ, 0<q ∧ Tendsto (fun n : ℕ => Real.log (Sg.model.partition u n)/n) atTop (𝓝 q) := by
  obtain ⟨b,h⟩ := S.valid
  obtain ⟨p₀,hp₀,hlim⟩ := S.negative
  let : TotallyDisconnectedSpace S.model.attractor := RecordedCovers.disconnected S.model h
    (hu.trans hut) ht1 hr (by linarith) hp₀ hlim
  have hi (i) : Function.Injective (S.model.rawOn h i) := fun x y he =>
    Subtype.ext (IntervalGeometry.injOn_of_deriv (S.regular _).2.1 (S.regular _).2.2.1
      ((S.model.isAttractor h).subset_I x.2) ((S.model.isAttractor h).subset_I y.2)
      (congrArg Subtype.val he))
  have hfixed : ¬∃ x, ∀ i, S.model.rawOn h i x = x := by
    rintro ⟨x,hx⟩
    have hy : r*x+1/6 = x := congrArg Subtype.val (hx .reset)
    have he : seed x = x := congrArg Subtype.val (hx .old)
    have hx2 : (x:ℝ) = 1/2 := by simp only [seed] at he; linarith
    rw [hx2] at hy
    linarith
  have hg := mul_pos (sub_pos.mpr hut) (neg_pos.mpr (Real.log_neg (by norm_num : (0:ℝ) < 1/3)
    (by norm_num)))
  have hlog := tendsto_const_div_atTop_nhds_zero_nat (Real.log ((1+Fintype.card C:ℕ):ℝ))
  obtain ⟨L,hL,hs,hgap⟩ := ((eventually_gt_atTop 0).and ((hlog.eventually_lt_const
    (show 0 < -p₀ by linarith)).and (hlog.eventually_lt_const hg))).exists
  have hcard : (Fintype.card (Letter C) : ℝ) = Fintype.card C + 2 := by
    simp [← Fintype.card_congr (proxy_equiv% (Letter C))]; ring
  let : Nonempty S.model.attractor := ⟨x₀⟩
  let : CompactSpace S.model.attractor :=
    isCompact_iff_compactSpace.mp (S.model.compact_attractor h)
  obtain ⟨μ,hprob,hμ,hstat⟩ := RecordedDynamics.exists_stationary_no_atoms
    (S.model.rawOn h) ⟨b,h.nonneg⟩ h.lt_one (S.model.rawOn_lipschitz h) hi hfixed
  obtain ⟨d,hdx,hdμ⟩ := S.model.find_patches h L x₀
    (fun v hv => hx v (List.length_pos_iff.mp ((Model.mem_shortWords L v).mp hv).1)) μ hμ
  let Q := S.model.openMany d.W d.χ
  have hv j : (Q j).Valid b := S.model.openMany_valid d.W d.χ h d.fresh d.flat j
  have hr3 : r ≤ 1/3 := by linarith
  have hraw j : (Q j).raw = S.model.raw := S.model.openMany_raw d.W d.χ j
  have he j : (Q j).attractor = S.model.attractor := S.model.openMany_attractor d.W d.χ j
  have ht := (hu.trans hut).le
  choose p hp using fun j => (Q j).has_pressure (hv j) hr hr3 t ht
  choose q hq using fun j => (Q j).has_pressure (hv j) hr hr3 u hu.le
  choose k hk using fun j => (Q j).one_piece_partition (hv j) (d.W j) (d.χ j) (he j ▸ d.on j)
    (he j ▸ d.off j) L hL (by rw [he,hraw]; exact d.no_return j) t
  obtain ⟨j,hj,hn,hpos⟩ := RecordedPressure.exists_finite_marking k (by simp) (by positivity) hr
    (fun j => (Q j).partition_pos hr hr3 t ht) hp hq hk
    (fun j => S.model.frozen_uniform_bound (Q j) h (hv j) (hraw j) hr.le hr3 μ hstat t ht)
    (fun j => (Q j).partition_exponent hr hr3 hut) hdμ
    (by rw [hcard]; exact Real.log_pos hfull) (by rw [tendsto_nhds_unique (hp 0) hlim]; linarith)
    hgap
  have hm : (Q j).mark x₀ ≠ none := fun hm =>
    let ⟨h0,h1⟩ := (S.model.openMany_mark d.W d.χ j x₀).mp hm; h1 0 hj (hdx h0)
  exact ⟨⟨Model.Gates S.J j,Q j,⟨b,hv j⟩,hraw j ▸ S.regular,
    S.model.openMany_cutoffs d.W d.χ _ S.smooth d.smooth j,
    S.model.openMany_cutoffs d.W d.χ _ S.compact d.compact j,hraw j ▸ S.image_raw,
    (S.model.openMany_affine d.W d.χ (Marker.marker_gap hr hr12) S.image_effective j).2,
    ⟨p j,hn,hp j⟩⟩,hraw j,hm,q j,hpos,hq j⟩

end SmoothDimensionDrop.FiniteStage
