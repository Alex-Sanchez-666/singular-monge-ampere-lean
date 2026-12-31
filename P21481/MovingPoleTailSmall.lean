import P21481.MovingPolePacking
import P21481.MovingPoleTailBound
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem moving_pole_tail_small (hd : Module.finrank ℝ E = d) (hd' : 1 < d)
    (D : ℕ → E ≃ₗ[ℝ] E) (Q : E →L[ℝ] E)
    (hD : Tendsto (fun i => (D i).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 Q))
    {v : E} (hv : ‖Q v‖ = 1) (hq : ∀ x, ⟪Q v,Q x⟫ • Q v = Q x)
    (w : ℕ → OrthonormalBasis (Fin d) ℝ E) (hw : ∀ n, w n 0 = ‖D n v‖⁻¹ • D n v)
    {b ε : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (he : 0 < ε) :
    ∀ᶠ n in atTop, singularRadialMeasure μ ((D n).symm '' shortTail (w n) 1 b) ≤
      ENNReal.ofReal ε * singularRadialMeasure μ ((D n).symm '' ball 0 1) := by
  let c := (2:ℝ)^(1-(d:ℝ))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (ε*c))
  have h1 : 1 ≤ ENNReal.ofReal ε * ((N:ℝ≥0∞) * ENNReal.ofReal c) := by
    have hh : 1 ≤ ε*((N:ℝ)*c) := by
      rw [mul_left_comm]
      exact ((div_lt_iff₀ (mul_pos he hc)).mp hN).le
    have h := ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_one,ENNReal.ofReal_mul he.le,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast] at h
  filter_upwards [moving_pole_tail_bound D Q hD hv hq w hw hb N] with n H
  have h := moving_pole_packing μ hd hd' (w n) (D n).symm hb hb' N H
  apply le_trans _ (mul_le_mul_of_nonneg_left h (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal ε))
  rw [← mul_assoc (N:ℝ≥0∞),← mul_assoc]
  exact le_mul_of_one_le_left bot_le h1
end P21481
