import P21481.AngularSecond
import P21481.AngularTraceSum
import P21481.ReplacementLimitTrace
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem polar_laplacian {θ : E} (hθ : ‖θ‖ = 1) (r : ℝ)
    {Z : E → ℝ} (hz : ContDiffAt ℝ 2 Z (r • θ)) :
    let b := stdOrthonormalBasis ℝ E
    let U := fun z : E => Z (r • (‖z‖⁻¹ • z))
    (∑ i, lineSecond U θ (b i)) =
      r^2 * ((∑ i, lineSecond Z (r • θ) (b i)) - lineSecond Z (r • θ) θ) -
        ((Module.finrank ℝ E:ℝ)-1)*r*lineFirst Z (r • θ) θ := by
  intro b U
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => angular_second hθ (b i) r hz)) ?_
  exact angular_trace_sum hθ r (fderiv ℝ (fderiv ℝ Z) (r • θ)) (fderiv ℝ Z (r • θ))

theorem polar_linear_equation {θ : E} (hθ : ‖θ‖ = 1) (r : ℝ)
    {Z : E → ℝ} (hz : ContDiffAt ℝ 2 Z (r • θ)) :
    let b := stdOrthonormalBasis ℝ E
    let d := (Module.finrank ℝ E:ℝ)
    let U := fun z : E => Z (r • (‖z‖⁻¹ • z))
    (∑ i, lineSecond Z (r • θ) (b i)) + (d-1)*lineSecond Z (r • θ) θ = 0 →
    d*r^2*lineSecond Z (r • θ) θ + (d-1)*r*lineFirst Z (r • θ) θ +
      (∑ i, lineSecond U θ (b i)) = 0 := by
  intro b d U h
  have he := polar_laplacian hθ r hz
  change (∑ i, lineSecond U θ (b i)) =
      r^2 * ((∑ i, lineSecond Z (r • θ) (b i)) - lineSecond Z (r • θ) θ) -
        (d-1)*r*lineFirst Z (r • θ) θ at he
  rw [he,eq_neg_of_add_eq_zero_left h]
  ring

end P21481
