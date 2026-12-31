import P21481.ScalarCoordinateBound
import P21481.VectorVarianceCoordinates
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem smooth_global_of_scalar (h : ScalarBrascampLieb μ) : SmoothGlobalVariance μ := by
  intro U V Z δ hd hu hv su sv lu lv lz
  have hs : ContDiff ℝ 2 V := sv.of_le (by simp)
  have hw : Continuous (compactWeight U V δ) := by
    have hU := su.continuous
    have hV := sv.continuous
    unfold compactWeight
    fun_prop
  refine vector_variance_of_coordinates μ hw lz.choose_spec.continuous
    (J := fun x => (fderiv ℝ Z x).toLinearMap)
    (L := fun x => shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ) ?_
    (scalar_coordinate_bound μ h hu hv (su.of_le (by simp)) sv
      lu.choose_spec lv.choose_spec lz.choose_spec hd)
  intro x v
  let C := (fderiv ℝ (gradient V) x).toLinearMap
  let T := shiftedInverse C δ
  have hp : ∀ u, 0 ≤ ⟪C u,u⟫ := convex_hessian_nonneg hv hs x
  have he : C (T v) + δ • T v = v := shifted_right_inverse (C := C) (T := T)
    (shiftedInverse_apply hd hp) v
  have hn : 0 ≤ ⟪C (T v) + δ • T v,T v⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact add_nonneg (hp _) (by positivity)
  rw [he] at hn
  exact hn

/-- The open-domain bound used for the projected ball, conditional only
on the scalar, smooth, whole-space literature input. -/
theorem weighted_variance_of_scalar (h : ScalarBrascampLieb μ) : WeightedVarianceBound μ :=
  weighted_variance_of_smooth_global μ (smooth_global_of_scalar μ h)

end P21481
