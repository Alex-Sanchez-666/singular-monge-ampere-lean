import P21481.SchauderFamilyBound
import P21481.SchauderScale
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem schProfile_uniform (c R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : E →L[ℝ] E, ‖B‖ ≤ R → ∀ v : E, ‖v‖ ≤ 1 →
      ‖fderiv ℝ (gradient (schProfile c B)) v‖ ≤ M := by
  apply schFamily_bound _ R
  change ContDiff ℝ 2 (fun p : (E →L[ℝ] E) × E => schCut (c * ⟪p.1 p.2,p.2⟫))
  exact schCut.contDiff.comp
    (contDiff_const.mul ((contDiff_fst.clm_apply contDiff_snd).inner ℝ contDiff_snd))

theorem schPull_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x w : E) (r : ℝ) :
    fderiv ℝ (gradient (fun z => f (r⁻¹ • (z-x)))) w =
      (r⁻¹)^2 • fderiv ℝ (gradient f) (r⁻¹ • (w-x)) := by
  have he (z : E) : r⁻¹ • (z-x) = -(r⁻¹ • x) + r⁻¹ • z := by
    rw [smul_sub,sub_eq_neg_add]
  simp_rw [he]
  exact schauder_hessian_scale (Eventually.of_forall fun _ => hf.contDiffAt)

omit [FiniteDimensional ℝ E] in
theorem schPull_support {f : E → ℝ} (hz : ∀ v, 1 ≤ ‖v‖ → f v = 0)
    (x : E) {r : ℝ} (hr : 0 < r) :
    tsupport (fun z => f (r⁻¹ • (z-x))) ⊆ closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  rw [mem_closedBall,dist_eq_norm]
  apply le_of_not_gt
  intro h
  apply hw
  apply hz
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,← div_eq_inv_mul,
    le_div_iff₀ hr,one_mul]
  exact h.le

end P21481
