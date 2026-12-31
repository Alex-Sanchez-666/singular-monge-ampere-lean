import P21481.MixedRankDerivative
import P21481.ModelHessianInverse
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem model_linearized_trace {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) {θ : E} (hθ : ‖θ‖ = 1) (H : E →L[ℝ] E) :
    let A := fderiv ℝ (gradient (modelRadial d ω)) (r • θ)
    let b := stdOrthonormalBasis ℝ E
    fderiv ℝ (fun T : E →L[ℝ] E => T.det) A H = 0 ↔
      (∑ i, ⟪b i,H (b i)⟫) + ((d:ℝ)-1) * ⟪θ,H θ⟫ = 0 := by
  intro A b
  have hx : r • θ ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hθ]; norm_num))
  have ha : 0 < A.det := by
    unfold A
    rw [model_hessian_det hd he hω hx]
    positivity
  let K := (1/ω)^((d:ℝ)⁻¹) * ‖r • θ‖ ^ ((d:ℝ)⁻¹ - 1)
  have hk : 0 < K := by unfold K; positivity
  let B := fun v : E => K⁻¹ • (v + ((d:ℝ)-1) • (⟪θ,v⟫ • θ))
  have hb : ∀ v, A (B v) = v := model_hessian_inverse hd hω hr hθ
  have hs : (∑ i, ⟪b i,θ⟫ * ⟪θ,H (b i)⟫) = ⟪θ,H θ⟫ := by
    have h := congrArg (fun z => ⟪θ,H z⟫) (b.sum_repr θ)
    simpa only [map_sum,map_smul,inner_sum,real_inner_smul_right,
      OrthonormalBasis.repr_apply_apply] using h
  have hq : (∑ i, ⟪b i,B (H (b i))⟫) =
      K⁻¹ * ((∑ i, ⟪b i,H (b i)⟫) + ((d:ℝ)-1) * ⟪θ,H θ⟫) := by
    rw [← hs,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [B,real_inner_smul_right,inner_add_right]
    ring
  rw [determinant_derivative_sum A H B hb]
  change A.det * (∑ i, ⟪b i,B (H (b i))⟫) = 0 ↔ _
  rw [hq,mul_eq_zero,or_iff_right ha.ne',mul_eq_zero,or_iff_right (inv_pos.mpr hk).ne']

end P21481
