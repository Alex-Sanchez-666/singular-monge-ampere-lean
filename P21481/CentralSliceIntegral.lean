import P21481.SliceMassBounds
import P21481.BoundedDensityIntegral
import P21481.AxisSplitting
import P21481.FiberHaar
import P21481.ProjectedBallBetween
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem central_slice_integral (μ : Measure E) [μ.IsAddHaarMeasure] (V : Submodule ℝ E)
    (ν : Measure V) [ν.IsAddHaarMeasure] (κ : Measure Vᗮ) [κ.IsAddHaarMeasure] :
    ∃ σ : ℝ≥0∞, 0 < σ ∧ σ ≠ ∞ ∧ ∀ (K : Set E), IsCompact K → Convex ℝ K →
      ∀ c R : ℝ, 0 < c → closedBall 0 (c*R) ⊆ V.orthogonalProjectionOnto '' K →
      V.orthogonalProjectionOnto '' K ⊆ closedBall 0 R →
      let m := κ (parallelSlice V K 0)
      σ * (ENNReal.ofReal ((1/2:ℝ)^Module.finrank ℝ Vᗮ)*m) * ν (closedBall 0 (c*R/2)) ≤ μ K ∧
      ENNReal.ofReal ((c/(1+c))^Module.finrank ℝ Vᗮ) * μ K ≤ σ*m * ν (closedBall 0 R) := by
  let e := (V.prodEquivOfIsCompl _ V.isCompl_orthogonal).toContinuousLinearEquiv
  obtain ⟨σ,hσ,hf,he⟩ := fiber_haar μ ν κ e
  refine ⟨σ,hσ,hf,?_⟩
  intro K hk hc c R h hp ho m
  rw [he K hk.measurableSet]
  apply bounded_density_integral ν (fun z => σ * κ (parallelSlice V K z))
    measurableSet_closedBall measurableSet_closedBall ENNReal.ofReal_ne_top
  · intro z hz
    exact mul_le_mul_of_nonneg_left (slice_mass_lower V κ hc hp z hz) zero_le
  · intro z hz
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (slice_mass_upper V κ hc h hp z hz) zero_le
  intro z hz
  have hem : parallelSlice V K z = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun hn => hz (ho (slice_base hn)))
  simp only [hem,measure_empty,mul_zero]

end P21481
