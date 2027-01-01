import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_slope_pair (h : PlaneCoordinates U X Y T) (p q y : ℝ) :
    (p-q)*(T p y-T q 0) + (Y (T p y,y)-Y (T q 0,0))*y ≥ 0 := by
  have h1 := h.support (T p y) y (T q 0) 0
  have h2 := h.support (T q 0) 0 (T p y) y
  rw [h.inverse] at h1 h2
  linarith only [h1,h2]

theorem plane_trace_mono (h : PlaneCoordinates U X Y T) :
    Monotone (fun p => T p 0) := by
  intro p q hp
  rcases hp.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
  simpa using plane_slope_pair h q p 0

end
end P21481
