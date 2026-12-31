import P21481.CoordinateEnergy
import P21481.SumLintegralLe
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E)

theorem vector_variance_of_coordinates {W : E → ℝ} (hw : Continuous W)
    {Z : E → E} (hz : Continuous Z) {J L : E → E →ₗ[ℝ] E}
    (hp : ∀ x v, 0 ≤ ⟪v,L x v⟫)
    (h : ∀ e : E, ∃ c : ℝ, (∫⁻ x, ENNReal.ofReal (W x) * ENNReal.ofReal ((⟪e,Z x⟫ - c)^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (W x) *
        ENNReal.ofReal ⟪LinearMap.adjoint (J x) e,L x (LinearMap.adjoint (J x) e)⟫ ∂μ) :
    ∃ a : E, (∫⁻ x, ENNReal.ofReal (W x) * ENNReal.ofReal (‖Z x - a‖^2) ∂μ) ≤
      ∫⁻ x, jacobianEnergy (W x) (J x) (L x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  choose c hc using (fun i => h (b i))
  let a := b.repr.symm (WithLp.toLp 2 c)
  have he (i) : ⟪b i,a⟫ = c i := by
    rw [← OrthonormalBasis.repr_apply_apply]
    unfold a
    rw [LinearIsometryEquiv.apply_symm_apply]
  let F := fun i x => ENNReal.ofReal (W x) * ENNReal.ofReal ((⟪b i,Z x⟫ - c i)^2)
  let G := fun i x => ENNReal.ofReal (W x) *
    ENNReal.ofReal ⟪LinearMap.adjoint (J x) (b i),L x (LinearMap.adjoint (J x) (b i))⟫
  have hm (i) : Measurable (F i) := by unfold F; fun_prop
  refine ⟨a,?_⟩
  calc
    _ = ∫⁻ x, ∑ i, F i x ∂μ := by
      apply lintegral_congr
      intro x
      simp only [coordinate_norm_sum b,inner_sub_right,he,Finset.mul_sum,F]
    _ = ∑ i, ∫⁻ x, F i x ∂μ := lintegral_finsetSum _ (fun i _ => hm i)
    _ ≤ ∑ i, ∫⁻ x, G i x ∂μ := Finset.sum_le_sum fun i _ => hc i
    _ ≤ ∫⁻ x, ∑ i, G i x ∂μ := sum_lintegral_le μ _ G
    _ = _ := by
      apply lintegral_congr
      intro x
      simp only [G,← Finset.mul_sum,coordinate_trace_sum b (J x) (L x) (hp x),jacobianEnergy]

end P21481
