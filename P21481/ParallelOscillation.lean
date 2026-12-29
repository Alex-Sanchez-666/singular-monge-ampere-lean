import P21481.UniformRayDrop
import P21481.Support
open Filter Metric Set Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {θ : E}

theorem parallel_tube_oscillation (K : Submodule ℝ E) (hc : ConvexOn ℝ univ u)
    (hn : ∀ z, 0 ≤ u z) {a : ℝ} (ha : 0 < a)
    (hz : ∀ v : K, ‖v‖ ≤ 2*a → ∀ t : ℝ, 0 ≤ t → u (t • (θ + (v:E))) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ closedBall (0:E) 1, ∀ v : K, ‖v‖ ≤ a →
      ∀ w : K, ‖w‖ ≤ a →
        u (z+(2*R) • θ+R • (v:E)+R • (w:E)) - u (z+(2*R) • θ+R • (v:E)) ≤ ε := by
  have hθ : ∀ t : ℝ, 0 ≤ t → u (t • θ) = 0 := by
    simpa using hz 0 (by simp; linarith)
  filter_upwards [uniform_ray_drop hc hn hθ (isCompact_closedBall 0 1) hε,
    eventually_ge_atTop (0:ℝ)] with R hR hr
  intro z hz' v hv w hw
  have h₁ := translate_zero_ray hc (hz (v+w) (by linarith [norm_add_le v w])) (z+R • θ) hr
  have h₂ := translate_zero_ray hc (hz (-v) (by rw [norm_neg]; linarith))
    (z+(2*R) • θ+R • (v:E)) hr
  rw [Submodule.coe_add,show z+R • θ+R • (θ+((v:E)+(w:E))) =
    z+(2*R) • θ+R • (v:E)+R • (w:E) by module] at h₁
  rw [Submodule.coe_neg,show z+(2*R) • θ+R • (v:E)+R • (θ+ -(v:E)) =
    z+(3*R) • θ by module] at h₂
  linarith [hR z hz' (3*R)]
end P21481
