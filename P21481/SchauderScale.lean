import P21481.NormalizedSchauder
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y : E} {s : ℝ} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem schauder_fderiv_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hd : DifferentiableAt ℝ f (x + s • y)) :
    fderiv ℝ (fun z => f (x + s • z)) y = s • fderiv ℝ f (x + s • y) := by
  have h := ((hasFDerivAt_id (𝕜:=ℝ) y).const_smul s).const_add x
  refine (hd.hasFDerivAt.comp y h).fderiv.trans ?_
  ext v
  simp

theorem schauder_gradient_scale (hd : DifferentiableAt ℝ u (x + s • y)) :
    gradient (fun z => u (x + s • z)) y = s • gradient u (x + s • y) := by
  unfold gradient
  rw [schauder_fderiv_scale hd,map_smul]

theorem schauder_hessian_scale (hu : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u (x + s • z)) :
    fderiv ℝ (gradient (fun z => u (x + s • z))) y =
      s^2 • fderiv ℝ (gradient u) (x + s • y) := by
  have he : gradient (fun z => u (x + s • z)) =ᶠ[𝓝 y]
      (fun z => s • gradient u (x + s • z)) := by
    filter_upwards [hu] with z hz
    exact schauder_gradient_scale (hz.differentiableAt (by norm_num))
  have hd := (gradient_c_one hu.self_of_nhds).differentiableAt one_ne_zero
  have hc := hd.comp y (show DifferentiableAt ℝ (fun z : E => x + s • z) y by fun_prop)
  rw [he.fderiv_eq]
  refine (hc.hasFDerivAt.const_smul s).fderiv.trans ?_
  rw [Function.comp_def,
    schauder_fderiv_scale (f:=gradient u) hd,smul_smul,pow_two]
end P21481
