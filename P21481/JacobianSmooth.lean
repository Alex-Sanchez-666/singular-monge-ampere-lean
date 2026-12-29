import P21481.RadialImageChange
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

open scoped ContDiff
variable {F : E → E} {J : E → E →L[ℝ] E}

theorem jacobian_smooth (h : ContDiffAt ℝ ∞ J x) :
    ContDiffAt ℝ ∞ (fun y => (J y).det) x := by
  classical
  let b := Module.finBasis ℝ E
  have hd (y : E) : (J y).det = (LinearMap.toMatrix b b (J y).toLinearMap).det :=
    (LinearMap.det_toMatrix b (J y).toLinearMap).symm
  simp only [hd,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (h.clm_apply (contDiffAt_const (c:=b i)))

variable [MeasurableSpace E]
theorem inverseDensity_smooth (μ : Measure E) (h : ContDiffAt ℝ ∞ F x)
    (hj : ContDiffAt ℝ ∞ J x) (hf : F x ≠ 0) (hn : (J x).det ≠ 0) :
    ContDiffAt ℝ ∞ (inverseDensity μ F J) x := by
  exact ((jacobian_smooth hj).abs hn).mul
    (contDiffAt_const.mul ((h.norm ℝ hf).rpow_const_of_ne (norm_ne_zero_iff.mpr hf)))
end P21481
