import P21481.ModelLinearizedTrace
import P21481.ReplacementLimitEquation
import P21481.C2HessianForm
import P21481.ModelHessianBounds
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem replacement_limit_trace {d : ℕ} (hd : 0 < d) (he : Module.finrank ℝ E = d)
    {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) {θ : E} (hθ : ‖θ‖ = 1)
    {D : Set E} (ho : IsOpen D) (hx : r • θ ∈ D) (h0 : (0:E) ∉ D)
    {Z : E → ℝ} {V : ℕ → E → ℝ} {a : ℕ → ℝ}
    (hz : ContDiffAt ℝ 2 Z (r • θ))
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ i, 0 < a i) :
    let W := modelRadial (E := E) d ω
    let b := stdOrthonormalBasis ℝ E
    (∀ᶠ i in atTop, ∀ y ∈ D, ContDiffAt ℝ 2 (V i) y ∧
      (fderiv ℝ (gradient (V i)) y).det = (fderiv ℝ (gradient W) y).det) →
    Tendsto (fun i => fderiv ℝ (gradient ((a i)⁻¹ • (V i - W))) (r • θ))
      atTop (𝓝 (fderiv ℝ (gradient Z) (r • θ))) →
    (∑ i, lineSecond Z (r • θ) (b i)) + ((d:ℝ)-1)*lineSecond Z (r • θ) θ = 0 := by
  intro W b hv ht
  have hw (y : E) (hy : y ∈ D) : ContDiffAt ℝ 2 W y :=
    (model_smooth_off_zero (show y ≠ 0 from fun h => h0 (h ▸ hy)) d ω).of_le (by simp)
  have h := (model_linearized_trace hd he hω hr hθ _).mp
    (replacement_limit_equation ho hx ha hp hw hv ht)
  have hh (v : E) : ⟪v,fderiv ℝ (gradient Z) (r • θ) v⟫ = lineSecond Z (r • θ) v :=
    (real_inner_comm _ _).trans ((c2_hessian_form hz).2 v)
  simpa only [hh] using h

end P21481
