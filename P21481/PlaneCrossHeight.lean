import P21481.PlaneMomentTail
open Set
namespace P21481
noncomputable section

def planeCrossHeight (c P : ℝ) := P^2/(4*c)

theorem plane_cross_pos {c P : ℝ} (hc : 0 < c) (hp : 0 < P) :
    0 < planeCrossHeight c P := by unfold planeCrossHeight; positivity

theorem plane_cross_upper {c P y : ℝ} (hc : 0 < c) (hp : 0 < P)
    (hy : planeCrossHeight c P ≤ y) :
    P ≤ Real.sqrt (4*c*y) ∧
    Real.sqrt (P / Real.sqrt (4*c*y)) = Real.sqrt (Real.sqrt (planeCrossHeight c P/y)) := by
  have hy' := (plane_cross_pos hc hp).trans_le hy
  unfold planeCrossHeight at *
  constructor
  · exact (Real.le_sqrt hp.le (by positivity)).mpr
      (by linarith only [(div_le_iff₀ (by positivity : 0 < 4*c)).mp hy])
  rw [show P^2/(4*c)/y = P^2/(4*c*y) by ring, Real.sqrt_div (sq_nonneg P),Real.sqrt_sq hp.le]

theorem plane_cross_lower {c P y : ℝ} (hc : 0 < c) (hp : 0 < P)
    (hy : 0 < y) (hl : y ≤ planeCrossHeight c P) :
    Real.sqrt (4*c*y) ≤ P ∧
    Real.sqrt (4*c*y)/P/y = (Real.sqrt (planeCrossHeight c P))⁻¹/Real.sqrt y := by
  unfold planeCrossHeight at *
  constructor
  · exact (Real.sqrt_le_iff).mpr ⟨hp.le,
      by linarith only [(le_div_iff₀ (by positivity : 0 < 4*c)).mp hl]⟩
  rw [Real.sqrt_div (sq_nonneg P),Real.sqrt_sq hp.le,Real.sqrt_mul (by positivity : 0 ≤ 4*c)]
  field_simp
  rw [Real.sq_sqrt hy.le]
end
end P21481
