import P21481.ModelRadialMass
open MeasureTheory Set Filter Metric Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_hessian_det {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {ω : ℝ} (hω : 0 < ω) {x : E} (hx : x ≠ 0) :
    (fderiv ℝ (gradient (modelRadial d ω)) x).det =
      ((d:ℝ)*ω)⁻¹ * ‖x‖^(1-(d:ℝ)) := by
  let K := (1/ω)^((d:ℝ)⁻¹)
  let p := (d:ℝ)⁻¹
  have h : gradient (modelRadial d ω) =ᶠ[𝓝 x] fun y => (K * ‖y‖^(p-1)) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (model_gradient hd ω hy).gradient
  rw [h.fderiv_eq,(radial_field_derivative K p hx).fderiv]
  exact model_det hd he hω hx

end P21481
