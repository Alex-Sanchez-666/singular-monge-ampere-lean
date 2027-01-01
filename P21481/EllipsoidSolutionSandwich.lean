import P21481.PullRadiusBoundary
import P21481.BlockEllipsoidScale
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {V : Submodule ℝ E} {R L K : ℝ}

theorem ellipsoid_solution_sandwich {u v : E → ℝ} {H G : ℝ}
    (hl : 0 < L) (hk : 0 < K)
    (f : FastDomain μ V (blockEllipsoid V R L) u H)
    (g : FastDomain μ V (blockEllipsoid V R K) v G)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (haK : a*K ≤ L)
    (hb : 0 < b) (hb' : b ≤ 1) (hbL : b*L ≤ K)
    {x : E} (hx : b⁻¹ • x ∈ blockEllipsoid V R L) :
    x ∈ blockEllipsoid V R K ∧
    pullRadius a (fun y => u y - H) x ≤ v x - G ∧
    v x - G ≤ pullRadius b⁻¹ (fun y => u y - H) x := by
  let D := blockEllipsoid V R L
  let F := blockEllipsoid V R K
  let B := (fun y : E => b⁻¹ • y) ⁻¹' D
  have hi : B ⊆ F := by
    intro y hy
    have h := block_ellipsoid_scale (R:=R) V hl hk hb hb' hbL
      (show b⁻¹ • y ∈ D from hy)
    simpa only [smul_inv_smul₀ hb.ne'] using h
  have hj : F ⊆ (fun y : E => a • y) ⁻¹' D :=
    block_ellipsoid_scale V hk hl ha ha' haK
  have hx' : x ∈ B := hx
  obtain ⟨h0,h1⟩ := f.unshift
  obtain ⟨h2,h3⟩ := g.unshift
  refine ⟨hi hx',?_,?_⟩
  · apply nested_zero_order μ g.opened g.bounded hj h2 (pull_radius_boundary f.opened h0 ha)
      _ h3 (pull_radius_mass μ ha h1) x (hi hx')
    intro y hy
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f.bounds _ hy).2) ha.le)
  exact nested_zero_order μ (f.opened.preimage (continuous_const.smul continuous_id))
    (g.bounded.subset hi) hi (pull_radius_boundary f.opened h0 (inv_pos.mpr hb)) h2
    (fun y hy => sub_nonpos.mpr (g.bounds y hy).2)
    (pull_radius_mass μ (inv_pos.mpr hb) h1) h3 x hx'

end P21481
