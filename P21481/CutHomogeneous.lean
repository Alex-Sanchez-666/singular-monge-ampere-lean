import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cut_homogeneous (α : Measure E) (R : E → ℝ≥0∞) (f : E → ℝ)
    (fh : ∀ θ : E, ∀ r : ℝ, 0 < r → f (r • θ) = r * f θ) :
    cutIntegral α R (fun x => ENNReal.ofReal (f x)) =
      ∫⁻ θ, ENNReal.ofReal (f θ) * (R θ ^ 2 / 2) ∂α := by
  unfold cutIntegral
  apply lintegral_congr
  intro θ
  dsimp only
  rw [← ray_cut_moment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases ht : r ∈ {t : ℝ | ENNReal.ofReal t < R θ}
  · rw [indicator_of_mem ht,indicator_of_mem ht,fh θ r hr,
      ENNReal.ofReal_mul (le_of_lt hr),mul_comm]
  rw [indicator_of_notMem ht,indicator_of_notMem ht,mul_zero]

end P21481
