import P21481.SectionHessianTest
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


theorem section_hessian_upper {B M q : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 < M)
    (hc : SectionHessianControl u B q)
    (hd : ∀ y ∈ closedBall (0:E) q, -M ≤ u y ∧ u y ≤ 0) :
    ‖fderiv ℝ (gradient u) 0‖ ≤ (2*M + 2*B*q^3)/q^2 := by
  obtain ⟨hs,he⟩ := section_hessian_test hq hB hc
  have h0 := hd 0 (mem_closedBall_self hq.le)
  let J := fderiv ℝ (gradient u) 0
  have hz : (0 : E →L[ℝ] E).IsSymmetric := by intro v w; simp
  change ‖J‖ ≤ _
  rw [← sub_zero J]
  refine section_operator_bound hs hz (by positivity) ?_
  intro y hy
  have hx : ‖q • y‖ = q := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq,hy,mul_one]
  have hp := hd (q • y) (mem_closedBall_zero_iff.mpr hx.le)
  have hn := hd (-(q • y)) (mem_closedBall_zero_iff.mpr (by rw [norm_neg,hx]))
  have h := abs_le.mp (he y hy)
  simp only [zero_apply,inner_zero_left,sub_zero]
  rw [le_div_iff₀ (sq_pos_of_pos hq)]
  have hm : |⟪J y,y⟫| * q^2 = |⟪J y,y⟫ * q^2| := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hq)]
  rw [hm,abs_le]
  unfold J
  constructor <;> linarith
end P21481
