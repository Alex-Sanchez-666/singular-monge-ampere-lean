import P21481.PlaneShiftFTC
import P21481.PlaneTraceIncrement
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


def planeWindow (T : ℝ → ℝ → ℝ) (s M p : ℝ) :=
  T (p+s) 0-T (p-s) 0+2*s*M

theorem plane_window_integral (h : PlaneCoordinates U X Y T) {s L M N : ℝ}
    (hs : 0 ≤ s) (hsl : s ≤ L) (hn : ∀ p : ℝ, |p| ≤ 2*L → |T p 0| ≤ N) :
    (∫ p in Icc (-L) L, planeWindow T s M p) ≤ 4*s*(N+L*M) := by
  have hl := hs.trans hsl
  have h1 := (abs_le.mp (plane_trace_increment h hs hn L (abs_of_nonneg hl).le hsl)).2
  have h2 := (abs_le.mp (plane_trace_increment h hs hn (-L)
    (by rw [abs_neg,abs_of_nonneg hl]) hsl)).1
  unfold planeWindow
  rw [plane_shift_ftc h hl]
  linarith only [h1,h2]

theorem plane_window_continuous (h : PlaneCoordinates U X Y T) (s M : ℝ) :
    Continuous (planeWindow T s M) := by
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  exact ((ht.comp (continuous_id'.add continuous_const)).sub
    (ht.comp (continuous_id'.sub continuous_const))).add continuous_const

end
end P21481
