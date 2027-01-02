import P21481.SectionPairSecondTest
import Mathlib.Analysis.InnerProductSpace.Rayleigh
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem section_operator_bound {P Q : E →L[ℝ] E} {C : ℝ}
    (hp : P.IsSymmetric) (hq : Q.IsSymmetric) (hc : 0 ≤ C)
    (h : ∀ y : E, ‖y‖ = 1 → |⟪P y,y⟫ - ⟪Q y,y⟫| ≤ C) :
    ‖P-Q‖ ≤ C := by
  have hs : (P-Q).IsSymmetric := hp.sub hq
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hs]
  apply ciSup_le
  intro y
  by_cases hy : y = 0
  · simpa [hy] using hc
  let z := ‖y‖⁻¹ • y
  have hn : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  rw [← (P-Q).rayleigh_smul y (inv_ne_zero (norm_ne_zero_iff.mpr hy))]
  change |(P-Q).rayleighQuotient z| ≤ C
  simpa [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    hn,inner_sub_left] using h z hn

def SectionQuadraticTest (u : E → ℝ) (P : E →L[ℝ] E) (B q : ℝ) : Prop :=
  P.IsSymmetric ∧ ∀ y : E, ‖y‖ = 1 →
    |u (q • y) + u (-(q • y)) - 2*u 0 - ⟪P y,y⟫*q^2| ≤ B*q^3

omit [FiniteDimensional ℝ E] in
theorem section_quadratic_control {v : E → ℝ} {c d e B q : ℝ}
    {P Q : E →L[ℝ] E} (he : ∀ y ∈ ball (0:E) r, |(u y + c) - (v y + d)| ≤ e)
    (hB : 0 ≤ B) (hq : 0 < q) (hr : q < r)
    (hu : SectionQuadraticTest u P B q) (hv : SectionQuadraticTest v Q B q) :
    ‖P-Q‖ ≤ 4*e/q^2 + 2*B*q := by
  have he' := (abs_nonneg _).trans (he 0 (mem_ball_self (hq.trans hr)))
  refine section_operator_bound hu.1 hv.1 (by positivity) ?_
  intro y hy
  have hm : q • y ∈ ball (0:E) r := by
    rwa [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hq,hy,mul_one]
  exact section_directional_comparison he hm hq (hu.2 y hy) (hv.2 y hy)
end P21481
