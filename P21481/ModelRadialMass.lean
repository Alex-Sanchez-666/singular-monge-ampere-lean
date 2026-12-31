import P21481.ModelGradient
import P21481.RadialFieldDerivative
import P21481.ModelDet
import P21481.RadialFieldInj
import P21481.Restriction
import P21481.BallDensity
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem model_radial_mass (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ}
    (hd : 0 < d) (he : Module.finrank ℝ E = d) {D A : Set E}
    (ho : IsOpen D) (ha : A ⊆ D) (hm : MeasurableSet A) (hz : (0:E) ∉ A) :
    μ (slopeImage D (modelRadial d (μ.real (ball (0:E) 1))) A) =
      singularRadialMeasure μ A := by
  let ω := μ.real (ball (0:E) 1)
  have hω : 0 < ω := inv_pos.mp (ball_density_pos μ)
  let K := (1/ω)^((d:ℝ)⁻¹)
  let p := (d:ℝ)⁻¹
  let F := fun y : E => (K * ‖y‖ ^ (p-1)) • y
  let J := fun x : E => (K * ‖x‖ ^ (p-1)) •
    (axisStretch (Submodule.span ℝ {x}) p).toContinuousLinearMap
  have hn (x : E) (hx : x ∈ A) : x ≠ 0 := fun e => hz (e ▸ hx)
  have hc := (model_radial_sections (E := E) hd hω).1
  have hi : slopeImage D (modelRadial d ω) A = F '' A := by
    rw [slopeImage_restrict hc (subset_univ D) (by rwa [ho.interior_eq])]
    ext y
    constructor
    · rintro ⟨x,hx,hy⟩
      have hg := model_gradient hd ω (hn x hx)
      exact ⟨x,hx,hg.gradient.symm.trans
        (gradient_eq_slope isOpen_univ (mem_univ _) hg.hasFDerivAt.differentiableAt hy)⟩
    rintro ⟨x,hx,rfl⟩
    have hg := model_gradient hd ω (hn x hx)
    refine ⟨x,hx,?_⟩
    rw [show F x = gradient (modelRadial d ω) x from hg.gradient.symm]
    exact gradient_slope isOpen_univ hc (mem_univ _) hg.hasFDerivAt.differentiableAt
  have hf : InjOn F A := (radial_field_inj (E := E) (K := K) (p := p)
    (by unfold K; positivity) (by unfold p; positivity)).mono (fun x hx => hn x hx)
  have hj : ∀ x ∈ A, HasFDerivWithinAt F (J x) A x :=
    fun x hx => (radial_field_derivative K p (hn x hx)).hasFDerivWithinAt
  rw [hi,← lintegral_abs_det_fderiv_eq_addHaar_image μ hm hj hf,
    singularRadialMeasure,withDensity_apply _ hm,he]
  apply setLIntegral_congr_fun hm
  intro x hx
  dsimp only [J,K,p]
  rw [model_det hd he hω (hn x hx),abs_of_pos (by have := hn x hx; positivity)]

end P21481
