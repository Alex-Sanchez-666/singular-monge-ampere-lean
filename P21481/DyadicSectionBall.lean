import P21481.ConvexFamilySubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem dyadic_section_ball {D : Set E} {f : E → ℝ} {a b H : ℝ}
    (hb : 1 < b)
    (hi : ∀ x ∈ ball (0:E) a, x ∈ D ∧ f x ≤ 1)
    (hc : ∀ h : ℝ, 0 < h → h ≤ H → ∀ x ∈ D, f x ≤ h/2 →
      b • x ∈ D ∧ f (b • x) ≤ h)
    (j : ℕ) (hj : (2:ℝ)^j ≤ H) :
    ∀ x ∈ ball (0:E) (a*b^j), x ∈ D ∧ f x ≤ 2^j := by
  induction j with
  | zero => simpa using hi
  | succ j ih =>
    rw [pow_succ] at hj ⊢
    have hp : 0 < b := by linarith
    intro x hx
    have h : b⁻¹ • x ∈ ball (0:E) (a*b^j) := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hp]
      rw [mem_ball,dist_zero_right] at hx
      convert hx using 1
      ring
    obtain ⟨hd,hf⟩ := ih (by linarith [show (0:ℝ) < 2^j by positivity]) _ h
    simpa [smul_inv_smul₀ hp.ne',pow_succ] using
      hc _ (by positivity) hj _ hd (by linarith)

end P21481
