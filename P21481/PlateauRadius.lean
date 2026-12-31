import P21481.RoundHeight
import P21481.RoundGradientMass
import P21481.BallDifferentiable
import P21481.BallSupport
import P21481.LimitGradientLaw
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The reference measure has radial interval density one. Comparing a
single ball therefore fixes the otherwise undetermined coefficient. -/
theorem plateau_radius (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : ℝ → NonemptyCompacts E) {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (h : ∀ v > 0, (B v : Set E) = closedBall 0 (r * v ^ ((d:ℝ)+1)⁻¹))
    (hm : (μ.restrict (heightDomain B)).map (gradient (limitHeight B)) =
      singularRadialMeasure μ) :
    r = (((d:ℝ)+1) / μ.real (ball (0:E) 1)) ^ ((d:ℝ)+1)⁻¹ := by
  cases d with
  | zero => omega
  | succ n =>
    have hd' : ((↑(n+1:ℕ):ℝ)+1) = (n:ℝ)+2 := by push_cast; ring
    rw [hd'] at h ⊢
    obtain ⟨hD,hG⟩ := round_height B n hr h
    rw [hD,Measure.restrict_univ,hG] at hm
    have ha := round_gradient_mass μ n (by positivity : 0 < ((n:ℝ)+2) / r^(n+2)) hm
    rw [ha,div_div_eq_mul_div]
    have he : ((n:ℝ)+2) * r^(n+2) / ((n:ℝ)+2) = r^(n+2) := by field_simp
    rw [he,show (n:ℝ)+2 = ↑(n+2:ℕ) by simp,
      Real.pow_rpow_inv_natCast hr.le (by omega)]

end P21481
