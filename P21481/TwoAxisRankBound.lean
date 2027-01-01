import P21481.SplitShortSections
import P21481.AxisStretch
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {d : ℕ}

theorem two_axis_rank_bound {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (hl : ∀ i : Fin d, i.val < 2 → R ≤ p.l i) (x : E) :
    ‖T ((longPlane p.v 2).starProjection x)‖ ≤ t/R * ‖x‖ := by
  let W := longPlane p.v 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x)
    (div_pos ht hR).le)
  apply axis_restricted_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w) (l:=fun j => t / p.l j)
    (axis_rank p hp) (div_pos ht hR).le
  intro i
  by_cases hi : i.val < 2
  · right
    rw [abs_of_pos (div_pos ht (p.pos i))]
    exact div_le_div_of_nonneg_left ht.le hR (hl i hi)
  have h : p.v i ∈ shortSpace p.v 2 := by
    intro j hj
    have hne : j ≠ i := by intro he; subst j; contradiction
    rw [orthonormal_iff_ite.mp p.v.orthonormal,ite_eq_right hne]
  left
  exact ((shortSpace p.v 2).mem_orthogonal _).mp (W.starProjection_apply_mem x) _ h

end P21481
