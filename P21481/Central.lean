import P21481.ScalePotential
import P21481.ScaleMeasure
import P21481.Restriction
import P21481.UnitSingleton
import P21481.SingletonDerivative
open MeasureTheory Metric Set
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {D : Set E} {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ}

theorem normalized_singleton (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u) :
    slopes D u 0 = {0} := by
  obtain ⟨m,M,a,hm,hM,ha,haD,h⟩ := hma
  let R := a/2
  have hR : 0 < R := half_pos ha
  have hra : R < a := half_lt_self ha
  have hD : closedBall (0:E) R ⊆ D := (closedBall_subset_ball hra).trans haD
  have hcont := rescaled_continuousOn hR ((hc.continuousOn ho).mono hD)
  have hc' := rescaled_convexOn hR (hc.subset hD (convex_closedBall _ _))
  have hn' := rescaled_nonneg hR (u:=u) (fun x hx => hn x (hD hx))
  rw [← slopes_restrict hc hD (ball_subset_interior_closedBall (mem_ball_self hR))]
  suffices h' : slopes (closedBall (0:E) 1) (rescaled u R) 0 = {0} by
    rwa [rescaled_slopes u hR,smul_zero] at h'
  apply unit_singleton μ hcont hc' (rescaled_zero R hu) hn'
    (mul_pos hm hR) (mul_pos (hm.trans_le hM) hR)
  intro s hs hms
  have hRs : R • s ⊆ ball (0:E) R := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : ‖x‖ < 1 := by simpa using hs hx
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hx'
  have hmeas : MeasurableSet (R • s) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding.measurableSet_image.mpr hms
  have hh := h (R • s) (hRs.trans (ball_subset_ball hra.le)) hmeas
  rw [radial_smul μ hR hms] at hh
  rw [rescaled_slopeImage u hR,slopeImage_closedBall_restrict hc hD hRs,
    ENNReal.ofReal_mul hm.le,ENNReal.ofReal_mul (hm.le.trans hM),mul_assoc,mul_assoc]
  exact hh

/-- Differentiability in th:local directly from the full singular measure
bounds, prior to any quantitative section control. -/
theorem central_differentiability (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hma : ComparableMA μ D u) :
    ∃ m, slopes D u 0 = {m} ∧ HasFDerivAt u (innerSL ℝ m) 0 := by
  have hz : (0:E) ∈ D := by
    obtain ⟨_,_,_,_,_,ha,hD,_⟩ := hma
    exact hD (mem_ball_self ha)
  obtain ⟨m,hm⟩ := slopes_nonempty ho hc hz
  have h := normalized_singleton ho (normalized_convex hc m) (normalized_zero u m)
    (normalized_nonneg hm) (comparable_normalized hma m)
  have hs : slopes D u 0 = {m} := by
    ext p
    rw [mem_singleton_iff,← sub_eq_zero,← mem_singleton_iff,← h,
      slope_normalized_iff,sub_add_cancel]
  exact ⟨m,hs,hasFDerivAt_of_slopes_singleton ho hz hc hs⟩
end P21481
