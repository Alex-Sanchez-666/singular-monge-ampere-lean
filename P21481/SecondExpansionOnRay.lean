import P21481.InverseHessiansAE
import P21481.SingularPolar
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

theorem second_expansion_on_ray {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, f (r • z) = r * f z)
    {x p : E} {A : E →L[ℝ] E} (h : SecondExpansion f (r • x) p A) :
    SecondExpansion f x p (r • A) := by
  constructor
  · intro u v
    change ⟪r • A u,v⟫ = ⟪u,r • A v⟫
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg (r * ·) (h.1 u v)
  intro ε hε
  have ht : Tendsto (fun v : E => r • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun v : E => r • v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (h.2 (ε/r) (div_pos hε hr))] with v hv
  rw [← smul_add,hf,hf,map_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg hr.le] at hv
  rw [smul_apply,real_inner_smul_left]
  apply le_of_mul_le_mul_left _ hr
  have ha (z : ℝ) : r * |z| = |r * z| := by rw [abs_mul,abs_of_pos hr]
  rw [ha]
  convert hv using 1
  · congr 1
    ring
  · field_simp

end P21481
