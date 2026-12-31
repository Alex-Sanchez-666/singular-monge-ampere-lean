import P21481.BallOfConstantRadial
import P21481.SupportConstantOfRadial
import P21481.RadialContactOfVariance
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ball_of_radial_contacts (μ : Measure E) [μ.IsAddHaarMeasure] (K : NonemptyCompacts E)
    (hc : Convex ℝ (K:Set E)) (hd : 1 < Module.finrank ℝ E)
    (hp : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < bodyGain K θ 0)
    (ha : ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, bodyGain K θ 0 • (θ:E) ∈ (K:Set E)) :
    ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  let : Nonempty (sphere (0:E) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨y,hy⟩ := hp.exists
  have hs (x : E) (hx : ‖x‖ = 1) : bodyGain K x 0 = bodyGain K y 0 :=
    support_constant_of_radial μ K hd ha hx (by simp)
  refine ⟨_,hy,ball_of_constant_radial μ K hc hy hs ?_⟩
  filter_upwards [ha] with θ ht
  rwa [hs θ (by simp)] at ht

end P21481
