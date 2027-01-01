import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_height_integral {L : ℝ} (hl : 0 ≤ L) (C : ℝ) :
    IntegrableOn (fun y => C/Real.sqrt y) (Ioc 0 (L^2)) ∧
    (∫ y in Ioc 0 (L^2), C/Real.sqrt y) = C*(2*L) := by
  have he : (fun y : ℝ => C/Real.sqrt y) =ᵐ[volume.restrict (Ioc 0 (L^2))]
      fun y => C*y^(-(1/2) : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.rpow_neg hy.1.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
  have hi : IntegrableOn (fun y : ℝ => y^(-(1/2) : ℝ)) (Ioc 0 (L^2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg L)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine ⟨(hi.const_mul C).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,← intervalIntegral.integral_of_le (sq_nonneg L),
    integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
    Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_sq hl]
  ring

end
end P21481
