import P21481.SectionHessianTest
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_affine_gradient (L : E →L[ℝ] E) (c : E) (t : ℝ)
    (hu : DifferentiableAt ℝ u (L x + c)) :
    gradient (fun y => t * u (L y + c)) x =
      t • L.adjoint (gradient u (L x + c)) := by
  apply ext_inner_right ℝ
  intro v
  have hd := (hu.hasFDerivAt.comp x (L.hasFDerivAt.add_const c)).const_mul t
  rw [inner_gradient_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    inner_gradient_left]
  exact congrArg (fun F : E →L[ℝ] ℝ => F v) hd.fderiv

theorem section_affine_hessian (L : E →L[ℝ] E) (c : E) (t : ℝ)
    (hu : ContDiffAt ℝ 2 u (L x + c)) (v : E) :
    ⟪fderiv ℝ (gradient (fun y => t * u (L y + c))) x v,v⟫ =
      t * ⟪fderiv ℝ (gradient u) (L x + c) (L v),L v⟫ := by
  have ht : Tendsto (fun y => L y + c) (𝓝 x) (𝓝 (L x + c)) :=
    (L.continuous.add continuous_const).continuousAt
  have he : gradient (fun y => t * u (L y + c)) =ᶠ[𝓝 x]
      (fun y => t • L.adjoint (gradient u (L y + c))) := by
    filter_upwards [ht.eventually (hu.eventually (by norm_num))] with y hy
    exact section_affine_gradient L c t (hy.differentiableAt (by norm_num))
  have hg := ((gradient_c_one hu).differentiableAt one_ne_zero).hasFDerivAt
  have hd := (L.adjoint.hasFDerivAt.comp x (hg.comp x (L.hasFDerivAt.add_const c))).const_smul t
  rw [he.fderiv_eq]
  change ⟪fderiv ℝ (t • (L.adjoint ∘ gradient u ∘ (fun w => L w + c))) x v,v⟫ = _
  rw [hd.fderiv,smul_apply,real_inner_smul_left,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]
  rfl
end P21481
