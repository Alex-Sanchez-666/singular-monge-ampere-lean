import P21481.TiltedHessianBounds
import P21481.SectionHeightBound
import P21481.SectionMapBounds
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem section_hessian_bounds (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E) {a b A C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hC : 0 < C) :
    ∃ B > (0:ℝ), ∃ M > (0:ℝ), ∀ r > (0:ℝ), ∀ (L : E ≃ₗ[ℝ] E) (v : E → ℝ)
      (x g : E) (k : ℝ),
    (∀ w, a*‖w‖^2 ≤ (3/4*(A*r^2))*‖L w‖^2 ∧ (3/4*(A*r^2))*‖L w‖^2 ≤ b*‖w‖^2) →
    let t := (volumeFactor L.symm ^ 2) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
    InteriorHalfEstimate (fun z => v (x + L.symm z) / t) C →
    let V := fun w => v w + (k + ⟪g,w⟫)
    let H := fderiv ℝ (gradient V)
    ∀ y, L (y-x) ∈ ball (0:E) (1/2) →
      ContDiffAt ℝ 2 V y ∧ ‖H y‖ ≤ B ∧ ∀ z, L (z-x) ∈ ball (0:E) (1/2) →
        ‖H y - H z‖ ≤ M * Real.sqrt (‖y-z‖/r) := by
  obtain ⟨P,hp,Q,hq,h⟩ := section_map_bounds (E := E) ha hb hA
  refine ⟨Q^2*P^2*C,by positivity,Q^2*P^2*C*Real.sqrt P,by positivity,?_⟩
  intro r hr L v x g k hl t hu V H y hy
  obtain ⟨h1,h2⟩ := h r hr L hl
  have ht : 0 < t := by
    have := volumeFactor_pos L.symm
    unfold t
    positivity
  have hs : t ≤ (Q*r)^2 := section_inverse_volume_bound μ hd L.symm (by positivity) h2
  let T := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hn : ‖T‖ ≤ P/r := T.opNorm_le_bound (by positivity) h1
  let u := fun z => v (x + L.symm z) / t
  have he : (fun w => t * u (T (w-x)) + (k + ⟪g,w⟫)) = V := by
    funext w
    change t * (v (x + L.symm (L (w-x))) / t) + _ = _
    rw [L.symm_apply_apply,add_comm x,sub_add_cancel,mul_div_cancel₀ _ ht.ne']
  have hh := tilted_hessian_bounds (u := u) x g k hp hr hC ht hs hn hu y hy
  rw [he] at hh
  exact ⟨section_pullback_twice ht hu hy g k,hh⟩

end P21481
