import P21481.RadialBallBound
import P21481.HalfBallMassLower
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem growth_of_volume_loss [Nontrivial E] (u : EntirePotential μ)
    (hu : u.Pinched (1/2)) {C t α : ℝ} (hc : 0 < C) (ht : 0 < t) (ha : 0 < α)
    (hv : ∀ s ≥ t, μ.real (sectionAt univ u.f s) ≤ C*s^α) :
    ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c * R^α⁻¹ < u.f x := by
  let c := (1 / (8*C)) ^ α⁻¹
  have hp : 0 < c := by unfold c; positivity
  refine ⟨c,hp,?_⟩
  filter_upwards [eventually_gt_atTop (8*C*t^α)] with R hr
  have hr' : 0 < R := lt_trans (by positivity) hr
  let M := c * R^α⁻¹
  have hm : 0 < M := by unfold M; positivity
  have he : M^α = 1/(8*C) * R := by
    unfold M c
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hr'.le,inv_mul_cancel₀ ha.ne',Real.rpow_one,Real.rpow_one]
  have hmt : t ≤ M := by
    by_contra! hh
    have hlu := Real.rpow_le_rpow hm.le hh.le ha.le
    rw [he,one_div,inv_mul_le_iff₀ (by positivity : 0 < 8*C)] at hlu
    exact hr.not_ge hlu
  by_contra! hs
  have h := half_ball_mass_lower u hu hr' hm (radial_ball_bound u.convex u.zero hr' hm.le hs)
  have h' := h.trans (hv M hmt)
  rw [he,← mul_assoc,show C*(1/(8*C)) = 1/8 by field_simp] at h'
  linarith

end P21481
