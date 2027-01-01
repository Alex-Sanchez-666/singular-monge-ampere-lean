import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_trace_increment (h : PlaneCoordinates U X Y T) {L s N : ℝ}
    (hs : 0 ≤ s) (hn : ∀ p : ℝ, |p| ≤ 2*L → |T p 0| ≤ N)
    (x : ℝ) (hx : |x| ≤ L) (hsl : s ≤ L) :
    |planeLegendre U T (x+s) 0 - planeLegendre U T (x-s) 0| ≤ 2*s*N := by
  have ha := abs_le.mp hx
  have hp := (abs_le.mp (hn (x+s) (abs_le.mpr (by constructor <;> linarith)))).2
  have hm := (abs_le.mp (hn (x-s) (abs_le.mpr (by constructor <;> linarith)))).1
  have h1 := (plane_legendre_sup h (x-s) 0).2
    (mem_range_self (f:=fun t => (x-s)*t-U (t,0)) (T (x+s) 0))
  have h2 := (plane_legendre_sup h (x+s) 0).2
    (mem_range_self (f:=fun t => (x+s)*t-U (t,0)) (T (x-s) 0))
  unfold planeLegendre at *
  exact abs_le.mpr ⟨by linarith only [h2,mul_le_mul_of_nonneg_left hm hs],
    by linarith only [h1,mul_le_mul_of_nonneg_left hp hs]⟩

end
end P21481
