import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessian_sub_on {D : Set E} (ho : IsOpen D) {V W : E → ℝ}
    (hV : ∀ x ∈ D, ContDiffAt ℝ 2 V x) (hW : ∀ x ∈ D, ContDiffAt ℝ 2 W x)
    {x : E} (hx : x ∈ D) :
    fderiv ℝ (gradient (V-W)) x = fderiv ℝ (gradient V) x - fderiv ℝ (gradient W) x := by
  have he : gradient (V-W) =ᶠ[𝓝 x] gradient V - gradient W := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have hd := ((hV y hy).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hW y hy).differentiableAt (by norm_num)).hasFDerivAt
    unfold gradient
    rw [hd.fderiv,map_sub]
    rfl
  rw [he.fderiv_eq]
  exact (((gradient_c_one (hV x hx)).differentiableAt one_ne_zero).hasFDerivAt.sub
    ((gradient_c_one (hW x hx)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

end P21481
