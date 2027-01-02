import P21481.Support
import P21481.PolarInclusion
import P21481.AffineTilt
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def exteriorPenalty (x : E) : ℝ := (max (‖x‖ - 1) 0)^2 / 2

omit [InnerProductSpace ℝ E] in
theorem penalty_zero (x : E) : exteriorPenalty x = 0 ↔ ‖x‖ ≤ 1 := by
  simp [exteriorPenalty]

/-- A global quadratic support at every exterior point. -/
theorem penalty_support {x : E} (hx : 1 < ‖x‖) :
    ∃ p : E, ∃ c > (0:ℝ), ∀ y : E,
      exteriorPenalty x + ⟪p,y-x⟫ + c * ‖y-x‖^2 ≤ exteriorPenalty y := by
  have hr : 0 < ‖x‖ := by linarith
  refine ⟨((‖x‖-1)/‖x‖) • x, (‖x‖-1)/(2*‖x‖), by positivity, ?_⟩
  intro y
  rw [exteriorPenalty, max_eq_left (by linarith : 0 ≤ ‖x‖-1),
    real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm y x]
  rcases le_total 1 ‖y‖ with hy | hy
  · rw [exteriorPenalty,max_eq_left (sub_nonneg.mpr hy)]
    field_simp
    nlinarith only [sq_nonneg (‖x‖-‖y‖)]
  · rw [(penalty_zero y).mpr hy]
    have hh : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hh.trans hx.le))]

theorem penalty_convex : ConvexOn ℝ univ (exteriorPenalty (E:=E)) := by
  have h (z : E) : (slopes univ exteriorPenalty z).Nonempty := by
    rcases le_or_gt ‖z‖ 1 with hz|hz
    · refine ⟨0,fun y _ => ?_⟩
      rw [(penalty_zero z).mpr hz,inner_zero_left,exteriorPenalty]
      rw [zero_add]
      positivity
    obtain ⟨p,c,hc,hs⟩ := penalty_support hz
    exact ⟨p,fun y _ => (le_add_of_nonneg_right (by positivity)).trans (hs y)⟩
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  obtain ⟨p,hp⟩ := h z
  have h1 := mul_le_mul_of_nonneg_left (hp x (mem_univ _)) ha
  have h2 := mul_le_mul_of_nonneg_left (hp y (mem_univ _)) hb
  rw [inner_sub_right] at h1 h2
  have he : ⟪p,z⟫ = a * ⟪p,x⟫ + b * ⟪p,y⟫ := by
    rw [show z = a • x + b • y from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change exteriorPenalty z ≤ a * exteriorPenalty x + b * exteriorPenalty y
  linarith only [h1,h2,he,congrArg (fun t : ℝ => t * (exteriorPenalty z - ⟪p,z⟫)) hab]
end P21481
