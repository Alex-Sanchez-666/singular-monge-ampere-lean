import P21481.TiltedHessian
import P21481.SandwichDifference
import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem tilted_hessian_bounds {u : E → ℝ} {L : E →L[ℝ] E} (x g : E) (k : ℝ)
    {P Q r C t : ℝ} (hp : 0 < P) (hr : 0 < r) (hc : 0 < C) (ht : 0 < t)
    (ht' : t ≤ (Q*r)^2) (hl : ‖L‖ ≤ P/r) (hu : InteriorHalfEstimate u C) :
    let H := fderiv ℝ (gradient (fun w => t * u (L (w-x)) + (k + ⟪g,w⟫)))
    let B := Q^2 * P^2 * C
    ∀ y, L (y-x) ∈ ball (0:E) (1/2) →
      ‖H y‖ ≤ B ∧ ∀ z, L (z-x) ∈ ball (0:E) (1/2) →
        ‖H y - H z‖ ≤ (B * Real.sqrt P) * Real.sqrt (‖y-z‖/r) := by
  intro H B y hy
  have hs : t * ‖L‖^2 ≤ Q^2 * P^2 := by
    refine (mul_le_mul ht' (pow_le_pow_left₀ (norm_nonneg _) hl 2)
      (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    field_simp
  have he (w : E) (hw : L (w-x) ∈ ball (0:E) (1/2)) :=
    tilted_hessian u L x g t k (hu.1 _ hw).1
  unfold H B
  rw [he y hy]
  constructor
  · exact (sandwich_norm _ _ ht).trans
      (mul_le_mul hs (hu.1 _ hy).2 (norm_nonneg _) (by positivity))
  intro z hz
  rw [he z hz]
  have hl' : ‖L (y-x) - L (z-x)‖ ≤ P * (‖y-z‖/r) := by
    rw [← map_sub,sub_sub_sub_cancel_right]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq
      (by ring))
  refine (sandwich_difference _ _ _ ht).trans ?_
  have h' := (hu.2 _ hy _ hz).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl') hc.le)
  refine (mul_le_mul hs h' (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hp.le]
  ring

end P21481
