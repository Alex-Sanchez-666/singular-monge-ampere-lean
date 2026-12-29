import P21481.WeightedDerivative
import P21481.AngularIntegral
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
universe u
variable {E B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {w : E} {W : Set E} {k : E → B}

variable [FiniteDimensional ℝ E]

theorem weightedRadial_smooth (n : ℕ) (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hk : ContDiffOn ℝ ∞ k W) : ContDiffOn ℝ ∞ (weightedRadial n k) W := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing B n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun w hw => (weightedRadial_deriv n ho hc h0 hw hk).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun w hw => (weightedRadial_deriv n ho hc h0 hw hk).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hk).2
    exact (ih (n+1) hd).congr fun w hw => (weightedRadial_deriv n ho hc h0 hw hk).fderiv

theorem angularIntegral_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (a : ℕ) (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g W) : ContDiffOn ℝ ∞ (angularIntegral a g) W := by
  have hder := fun w hw => weightedRadial_deriv (a-1) ho hc h0 (w:=w) hw hg
  rw [contDiffOn_infty_iff_fderiv_of_isOpen ho]
  refine ⟨fun w hw => (hder w hw).differentiableAt.differentiableWithinAt,?_⟩
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hg).2
  exact (weightedRadial_smooth (a-1+1) ho hc h0 hd).congr fun w hw => (hder w hw).fderiv
end P21481
