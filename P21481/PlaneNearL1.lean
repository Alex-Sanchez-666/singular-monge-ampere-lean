import P21481.PlaneWindowMajorant
import P21481.PlaneNearWindow
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_near_L1 (h : PlaneCoordinates U X Y T)
    {s L M N : ℝ} (hs : 0 < s) (hsl : s ≤ L)
    (hn : ∀ q : ℝ, |q| ≤ 2*L → |T q 0| ≤ N)
    (hm : ∀ q t : ℝ, |q| ≤ 2*L → |t| ≤ s^2 → |Y (T q t,t)| ≤ M) :
    (∫ p in Icc (-L) L, |planeNearFlux T (s^2) p - Real.arsinh (T p 0/s^2)|) ≤
      8*(N+L*M)/s ∧
    (∫ p in Icc (-L) L, |planeNearFlux T (s^2) p|) ≤
      (8*(N+L*M)+6*L*Real.sqrt N)/s := by
  have ht : Continuous (fun p => T p 0) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  have hf := plane_near_continuous h (s^2)
  have hw := plane_near_window h hs hsl hn hm
  constructor
  · apply le_trans (plane_window_majorant (A:=2/s^2) (B:=0) (M:=M) h hs.le hsl hn
      (by positivity) (hf.sub (Real.continuous_arsinh.comp (ht.div_const (s^2))))
      (fun p hp => by rw [add_zero]; exact (hw p hp).1))
    exact le_of_eq (by field_simp; ring)
  apply le_trans (plane_window_majorant (A:=2/s^2) (B:=3*Real.sqrt N/s) (M:=M)
    h hs.le hsl hn (by positivity) hf (fun p hp => (hw p hp).2))
  exact le_of_eq (by field_simp; ring)

end
end P21481
