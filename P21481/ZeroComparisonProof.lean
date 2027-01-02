import P21481.ZeroBoundaryConvex
import P21481.StrictGapRegion
import P21481.ShearComparison
import P21481.SlopeImageHeightMul
import P21481.LocalSlopeBound
import P21481.PolarInclusion
import P21481.AffineTilt
import P21481.Support

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
/-- Slopes over a compact subset of an open convex domain have finite mass. -/
theorem zero_comparison_compact_finite {D K : Set E} {u : E → ℝ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D u) (hk : IsCompact K) (hKD : K ⊆ D) :
    μ (slopeImage D u K) ≠ ⊤ := by
  have hloc (x : K) : ∃ U : Set E, U ∈ 𝓝 (x:E) ∧ U ⊆ D ∧
      ∃ M : ℝ, 0 < M ∧ slopeImage D u U ⊆ ball (0:E) M :=
    slopes_locally_bounded hc (by rw [ho.interior_eq]; exact hKD x.property)
  choose U hU hUD M hM hbound using hloc
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x : K => interior (U x))
    (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hU ⟨x,hx⟩)⟩)
  have hs : slopeImage D u K ⊆ closedBall (0:E) (∑ x ∈ t, M x) := by
    rintro p ⟨x,hx,hp⟩
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ht hx)
    have hnorm := hbound z ⟨x,interior_subset hxz,hp⟩
    rw [mem_ball,dist_zero_right] at hnorm
    rw [mem_closedBall,dist_zero_right]
    exact hnorm.le.trans (Finset.single_le_sum (fun y _ => (hM y).le) hz)
  exact ((measure_mono hs).trans_lt measure_closedBall_lt_top).ne

/-- A strict gap over a compact comparison region forces positive lower mass. -/
theorem zero_comparison_gap_positive {D G : Set E} {u v : E → ℝ}
    (ho : IsOpen D) (hu : ConvexOn ℝ D u) (hv : ConvexOn ℝ D v)
    (_hg : IsOpen G) (hk : IsCompact (closure G)) (hGD : closure G ⊆ D)
    (hne : G.Nonempty) (hgap : ∀ x ∈ G, u x < v x)
    (hfront : ∀ x ∈ frontier G, v x ≤ u x) :
    0 < μ (slopeImage D u G) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,hp⟩ := slopes_nonempty ho hv (hGD (subset_closure hx))
  let H := v x - u x
  have hH : 0 < H := sub_pos.mpr (hgap x hx)
  let w := fun y => u y - 1 * (⟪p,y-x⟫ + v x)
  have hw := affine_tilt_convex hu x p 1 (v x)
  have hwx : w x = -H := by simp [w,H]
  have hb : ∀ y ∈ frontier G, 0 ≤ w y := by
    intro y hy
    have h := hp y (hGD hy.1)
    have h' := hfront y hy
    simp only [w,one_mul]
    linarith
  have hpol := polar_subset_slopes hw hGD hk
    ((hw.continuousOn ho).mono hGD) hx hwx hH hb
  obtain ⟨R,hR,hbound⟩ := hk.isBounded.exists_pos_norm_le
  let r := H / (2 * (R + ‖x‖ + 1))
  have hr : 0 < r := by unfold r; positivity
  have hsub : ball (0:E) r ⊆ slopeImage D w G := by
    apply Subset.trans _ hpol
    intro q hq y hy
    rw [mem_ball,dist_zero_right] at hq
    have hyb : ‖y-x‖ ≤ R + ‖x‖ + 1 :=
      (norm_sub_le y x).trans ((add_le_add_left (hbound y (subset_closure hy)) _).trans
        (le_add_of_nonneg_right zero_le_one))
    apply (real_inner_le_norm q (y-x)).trans
    have hmul := mul_le_mul_of_nonneg_left hyb (norm_nonneg q)
    have hq' : ‖q‖ * (R + ‖x‖ + 1) < H/2 := by
      apply (lt_div_iff₀ (show 0 < R + ‖x‖ + 1 by positivity)).mp
      simpa only [r,div_mul_eq_div_div] using hq
    exact hmul.trans hq'.le
  have hmass := (measure_ball_pos μ (0:E) hr).trans_le (measure_mono hsub)
  change 0 < μ (slopeImage D (fun y => u y - 1 * (⟪p,y-x⟫ + v x)) G) at hmass
  rwa [affine_tilt_mass] at hmass

/-- The zero-boundary Alexandrov comparison principle in positive dimension. -/
theorem alexandrov_zero_comparison_proved [Nontrivial E] : AlexandrovZeroComparison μ := by
  intro S ho hb _ _ u v hu hv hmeasure x hx
  by_contra hle
  have hlt : u x < v x := lt_of_not_ge hle
  obtain ⟨c,b,G,hc,hG,hne,hGS,hgap,hfront⟩ :=
    strict_gap_region ho hb hu.2.1 hv.2.1
      (fun y hy => by rw [hu.2.2 y hy,hv.2.2 y hy]) hx hlt
  let W := fun y => c * v y + b
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hW : ConvexOn ℝ S W :=
    ((hv.mul hc0.le).1).add (convexOn_const b hv.1.1)
  have hk : IsCompact (closure G) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_closure
      (hGS.trans subset_closure)
  have hi : slopeImage S W G ⊆ slopeImage S u G :=
    comparison_slope_image hG hk hGS hGS hu.1 (hu.2.1.mono
      (hGS.trans subset_closure)) hgap hfront
  have hmpos : 0 < μ (slopeImage S u G) :=
    zero_comparison_gap_positive μ ho hu.1 hW hG hk hGS hne hgap hfront
  have hmfin : μ (slopeImage S u G) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (zero_comparison_compact_finite μ ho hu.1 hk hGS)
    apply measure_mono
    rintro p ⟨y,hy,hp⟩
    exact ⟨y,subset_closure hy,hp⟩
  have heq : μ (slopeImage S W G) =
      ENNReal.ofReal (c^Module.finrank ℝ E) * μ (slopeImage S v G) := by
    have h := affine_tilt_mass μ S G (fun y => c*v y) (0:E) (0:E) 1 (-b)
    simpa only [inner_zero_left,zero_add,one_mul,sub_neg_eq_add] using
      h.trans (slope_image_height_mass μ S G v hc0)
  have horder := hmeasure G (subset_closure.trans hGS) hG.measurableSet
  have hbound : μ (slopeImage S W G) ≤ μ (slopeImage S u G) := (measure_mono hi)
  rw [heq] at hbound
  have hself : ENNReal.ofReal (c^Module.finrank ℝ E) * μ (slopeImage S u G) ≤
      μ (slopeImage S u G) :=
    (mul_le_mul_right horder _).trans hbound
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos (R:=ℝ) (M:=E)
  have hpow : 1 < c^Module.finrank ℝ E := one_lt_pow₀ hc hd.ne'
  have hreal := ENNReal.toReal_mono hmfin hself
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hreal
  have hr := ENNReal.toReal_pos hmpos.ne' hmfin
  nlinarith
end P21481
