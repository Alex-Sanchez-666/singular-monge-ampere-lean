import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def meanDifferential (F : X → ℝ) (A B : X) : X →L[ℝ] ℝ :=
  ∫ t in Ioc (0:ℝ) 1, fderiv ℝ F (A + t • (B-A))

theorem mean_differential_eq {F : X → ℝ} (hf : ContDiff ℝ 1 F) (A B : X) :
    meanDifferential F A B (B-A) = F B - F A := by
  let p := fun t : ℝ => A + t • (B-A)
  have hc : Continuous (fun t => fderiv ℝ F (p t)) :=
    (hf.continuous_fderiv one_ne_zero).comp (by unfold p; fun_prop)
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (F ∘ p) (fderiv ℝ F (p t) (B-A)) t := by
    have hp : HasDerivAt p (B-A) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (B-A)).const_add A)
    exact ((hf.differentiable one_ne_zero (p t)).hasFDerivAt.comp_hasDerivAt t hp)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  unfold meanDifferential
  rw [ContinuousLinearMap.integral_apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  simpa [p,add_comm A] using he

end P21481
