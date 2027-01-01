import P21481.PlaneWindowIntegral
import P21481.PlaneSecantBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_trace_L1 (h : PlaneCoordinates U X Y T)
    {s y L M N : ℝ} (hs : 0 < s) (hy : |y| = s^2) (hsl : s ≤ L)
    (hn : ∀ q : ℝ, |q| ≤ 2*L → |T q 0| ≤ N)
    (h0 : ∀ q : ℝ, |q| ≤ 2*L → |Y (T q 0,0)| ≤ M)
    (h1 : ∀ q : ℝ, |q| ≤ L → |Y (T q y,y)| ≤ M) :
    (∫ p in Icc (-L) L, |T p y-T p 0|) ≤ 4*s*(N+L*M) := by
  have ht (t : ℝ) : Continuous (fun p => T p t) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  apply le_trans _ (plane_window_integral (M:=M) h hs.le hsl hn)
  apply setIntegral_mono_on (((ht y).sub (ht 0)).abs.continuousOn.integrableOn_compact isCompact_Icc)
    ((plane_window_continuous h s M).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  exact fun p hp => plane_secant_bound h hs hy hsl h0 h1 p (abs_le.mpr hp)

end
end P21481
