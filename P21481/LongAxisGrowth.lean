import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem long_axis_growth {d : ℕ} [NeZero d] {L M : E ≃ₗ[ℝ] E}
    (p : PrincipalFrame L d) (r : PrincipalFrame M d) (k : Fin d)
    {S K : Set E} {a : E} {B q : ℝ} (hq : 0 < q)
    (hs : Bornology.IsBounded S) (hi : closedBall a 1 ⊆ L ⁻¹' S)
    (hg : q/2 ≤ diam K / diam S) (hl : ∀ j < k, (1/4) * diam K ≤ B * r.l j) :
    ∀ j < k, (q/8) * p.l j ≤ B * r.l j := by
  have hd := (p.pos 0).trans_le (axis_le_diameter p hs hi)
  have hg' := (le_div_iff₀ hd).mp hg
  intro j hj
  have hu := (p.order (Fin.zero_le j)).trans (axis_le_diameter p hs hi)
  exact le_trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ q/8))
    (le_trans (by linarith : q/8 * diam S ≤ (1/4)*diam K) (hl j hj))

end P21481
