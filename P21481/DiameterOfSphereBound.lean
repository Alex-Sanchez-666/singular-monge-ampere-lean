import P21481.ChartSmallBound
import P21481.ScaledSphereMaximizer
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem diameter_of_sphere_bound {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    {R t : ℝ} (hr : 0 < R) (ht : 0 < t) (hm : sphereMaximum f R ≤ t) :
    diam (sectionAt univ f t)*R ≤ 4*t := by
  have h (y) (hy : y ∈ sectionAt univ f t) : ‖y‖*R ≤ 2*t := by
    by_cases hz : y = 0
    · simp [hz,ht.le]
    have hp := norm_pos_iff.mpr hz
    let x := (R/‖y‖) • y
    have hx : x ∈ sphere (0:E) R := by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (div_pos hr hp).le,
        div_mul_cancel₀ _ hp.ne']
    have hu : f x ≤ sphereMaximum f R := le_csSup ((isCompact_sphere (0:E) R).bddAbove_image
      ((hc.continuousOn isOpen_univ).mono (subset_univ _))) (mem_image_of_mem _ hx)
    have he : ⟪y,x⟫ = ‖y‖*R := by
      unfold x
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    linarith [hy x (mem_univ _)]
  rw [← le_div_iff₀ hr]
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans ((le_div_iff₀ hr).mpr ?_)
  linarith [h x hx,h y hy]

end P21481
