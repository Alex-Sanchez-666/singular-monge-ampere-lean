import P21481.BoundarySupport
import P21481.IntervalSection
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Set E} {x y v : E}

/-- Local defining functions are negative on the inside, vanish on the
boundary and have positive second derivative in nonzero tangent directions. -/
def PositiveBoundaryCurvature (W : Set E) : Prop :=
  ∀ y ∈ frontier W, ∃ ρ : E → ℝ, ContDiffAt ℝ ∞ ρ y ∧
    (∀ᶠ z in 𝓝 y, (z ∈ W → ρ z < 0) ∧ (z ∈ frontier W → ρ z = 0)) ∧
    fderiv ℝ ρ y ≠ 0 ∧
    ∀ u : E, u ≠ 0 → lineFirst ρ y u = 0 → 0 < lineSecond ρ y u

theorem curved_of_geometry (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (h : Module.finrank ℝ E = 1 ∨ PositiveBoundaryCurvature W) : CurvedSection W := by
  rcases h with hd|hp
  · exact interval_curved hd hc (ho.mem_nhds h0)
  intro y hy
  obtain ⟨ρ,hs,hρ,hn,ht⟩ := hp y hy
  exact ⟨ρ,hs,hρ.mono (fun _ hz => hz.2),boundary_radial_pos ho hc h0 hy
    (hs.differentiableAt (by simp)) (hρ.self_of_nhds.2 hy)
    (hρ.mono fun _ hz => hz.1) hn,ht⟩
end P21481
