import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_power_factor {ρ : ℝ} (hp : 0 < ρ) (b : ℝ) (d : ℕ) :
    b / (d+1:ℝ) * (ρ ^ (d+1)) ^ (b/(d+1:ℝ)-1) =
      b / (d+1:ℝ) * ρ ^ (b-(d+1:ℝ)) := by
  rw [← Real.rpow_natCast_mul hp.le]
  push_cast
  rw [mul_sub,mul_div_cancel₀ _ (by positivity),mul_one]

theorem gauge_power_ratio {ρ : ℝ} (hp : 0 < ρ) (b : ℝ) (d : ℕ) :
    b * ρ ^ (b-1) * ((d+1:ℝ) * ρ^d)⁻¹ =
      b / (d+1:ℝ) * (ρ ^ (d+1)) ^ (b/(d+1:ℝ)-1) := by
  rw [gauge_power_factor hp,Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hp,
    Real.rpow_add hp,Real.rpow_one,Real.rpow_natCast]
  field_simp

end P21481
