import Mathlib.Analysis.Calculus.FDeriv.Basic
import P21481.ConvexRegions

/-!
# Differentiability from a singleton subdifferential

Compactness and closedness of the subgradient graph imply uniform
convergence of nearby slopes to the unique slope at zero. Supporting
inequalities then give the Fréchet derivative directly.
-/

namespace P21481

open Set Metric Filter Asymptotics
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every nearby supporting slope is uniformly close to the unique
supporting slope at zero. -/
theorem slopes_near_singleton {D : Set E} {u : E → ℝ} {m : E}
    (ho : IsOpen D) (hz : (0 : E) ∈ D) (hc : ConvexOn ℝ D u)
    (hs : slopes D u 0 = {m}) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ y ∈ slopes D u x, ‖y - m‖ ≤ ε := by
  obtain ⟨R, hR, hcompact, _, hlimit⟩ := convex_regions_compact_tendsto ho hc hz
  rw [hs] at hlimit
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimit ε hε
  let a := min R (δ / 2)
  have ha : 0 < a := lt_min hR (half_pos hδ)
  have haR : a ≤ R := min_le_left _ _
  have haδ : a < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hca := hcompact a ⟨ha.le, haR⟩
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hca.2
    (singleton_nonempty m) hca.1.isBounded isCompact_singleton.isBounded
  have hhd : hausdorffDist (slopeRegion (slopes D u) a) {m} < ε := by
    have hd' := hd (show a ∈ Ici (0 : ℝ) from ha.le)
      (show dist a 0 < δ by simpa [Real.dist_eq, abs_of_pos ha] using haδ)
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hd'
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨a, ha, ?_⟩
  intro x hx y hy
  have hxn : ‖x‖ ≤ a := by simpa [dist_eq_norm] using hx.le
  have hymem : y ∈ slopeRegion (slopes D u) a := ⟨x, hxn, hy⟩
  have hi := infDist_le_hausdorffDist_of_mem hymem hfin
  have hinorm : ‖y - m‖ ≤ hausdorffDist (slopeRegion (slopes D u) a) {m} := by
    simpa [infDist_singleton, dist_eq_norm] using hi
  exact hinorm.trans hhd.le

/-- A finite convex function on an open neighborhood with singleton
subdifferential at zero is Fréchet differentiable there. -/
theorem hasFDerivAt_of_slopes_singleton {D : Set E} {u : E → ℝ} {m : E}
    (ho : IsOpen D) (hz : (0 : E) ∈ D) (hc : ConvexOn ℝ D u)
    (hs : slopes D u 0 = {m}) :
    HasFDerivAt u (innerSL ℝ m) 0 := by
  have hm : m ∈ slopes D u 0 := by rw [hs]; exact mem_singleton m
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  filter_upwards [ho.mem_nhds hz, slopes_near_singleton ho hz hc hs hε] with x hx hslopes
  obtain ⟨y, hy⟩ := slopes_nonempty ho hc hx
  have hlo := hm x hx
  have hhi := hy 0 hz
  simp only [sub_zero] at hlo
  simp only [zero_sub, inner_neg_right] at hhi
  have hnonneg : 0 ≤ u x - u 0 - ⟪m, x⟫ := by linarith
  have hupper : u x - u 0 - ⟪m, x⟫ ≤ ⟪y - m, x⟫ := by
    rw [inner_sub_left]
    linarith
  simp only [zero_add, innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper.trans ((real_inner_le_norm (y - m) x).trans
    (mul_le_mul_of_nonneg_right (hslopes y hy) (norm_nonneg x)))

end P21481
