import Mathlib.Analysis.Convex.Measure
import P21481.GlobalContactDimension
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

theorem disk_in_span {S : Set E} (hc : Convex ℝ S) (hz : (0:E) ∈ S) :
    ∃ θ : E, ∃ a : ℝ, 0 < a ∧
      ∀ v : Submodule.span ℝ S, ‖v‖ ≤ 2*a → θ + (v:E) ∈ S := by
  let K := Submodule.span ℝ S
  let T : Set K := ((↑) : K → E) ⁻¹' S
  have hT : Convex ℝ T := hc.linear_preimage K.subtype
  have h0 : (0:K) ∈ affineSpan ℝ T := subset_affineSpan ℝ T (show (0:K) ∈ T from hz)
  have htop : affineSpan ℝ T = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,h0⟩).mp
    have hh : Submodule.span ℝ T ≤ (affineSpan ℝ T).direction := by
      apply Submodule.span_le.mpr
      intro z h
      simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T h) h0
    have he : Submodule.span ℝ T = ⊤ := Submodule.span_span_coe_preimage
    exact top_unique (he ▸ hh)
  obtain ⟨θ,hθ⟩ := hT.interior_nonempty_iff_affineSpan_eq_top.mpr htop
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hθ)
  refine ⟨θ,r/2,half_pos hr,?_⟩
  intro v hv
  apply h (show θ+v ∈ closedBall θ r from ?_)
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  linarith

open MeasureTheory
theorem dimension_of_zero_rays [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : 2 ≤ Module.finrank ℝ E)
    (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z)
    {S : Set E} (hs : Convex ℝ S) (h0 : (0:E) ∈ S)
    (hz : ∀ v ∈ S, ∀ t : ℝ, 0 ≤ t → u (t • v) = 0)
    {m : ℝ} (hm : 0 < m) (hl : ∀ A : Set E, IsCompact A →
      ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage univ u A)) :
    2 * Module.finrank ℝ (Submodule.span ℝ S) < Module.finrank ℝ E - 1 := by
  obtain ⟨θ,a,ha,H⟩ := disk_in_span hs h0
  exact global_contact_dimension μ (Submodule.span ℝ S) hd hc hn ha
    (θ:=θ) (fun v hv => hz _ (H v hv)) hm hl
end P21481
