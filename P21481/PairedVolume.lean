import P21481.AxisProduct
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem paired_volume (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) :
    volumeFactor L * volumeFactor T = t ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have ha : LinearMap.det L.toLinearMap.adjoint = LinearMap.det L.toLinearMap := by
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    simp
  have he : L.toLinearMap.adjoint ∘ₗ T.toLinearMap = t • LinearMap.id := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right,LinearMap.smul_apply,
      LinearMap.id_apply,real_inner_smul_right]
    exact hp x y
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,ha,LinearMap.det_smul,LinearMap.det_id,mul_one] at hd
  unfold volumeFactor
  rw [← abs_mul,hd,abs_of_pos (by positivity)]
end P21481
