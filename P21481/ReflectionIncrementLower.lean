import P21481.ConeWeightContraction
import P21481.HemisphereReflectionGap
import P21481.ShearComparison
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal

omit [FiniteDimensional ℝ E] in
theorem interior_cone_perturbation {O : Set E} {e : E} {r : ℝ}
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    (hb : ball e r ⊆ O) {u : E} {a δ : ℝ}
    (ha : 0 < a) (hd : 0 < δ) (hu : δ * ‖u‖ < a*r) :
    a • e + δ • u ∈ closure O := by
  have h : e + (δ/a) • u ∈ ball e r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hd ha),div_mul_eq_mul_div]
    exact (div_lt_iff₀ ha).mpr (by linarith)
  have hi := hs a ha _ (subset_closure (hb h))
  rwa [smul_add,smul_smul,mul_div_cancel₀ _ ha.ne'] at hi

omit [FiniteDimensional ℝ E] in
theorem reflection_increment_lower {F : E → ℝ} {e x y p : E} {c δ M : ℝ}
    (hy : y = x - (2*⟪e,x⟫) • e) (hp : p ∈ slopes univ F y)
    (h : F x < (1+δ)*F y + c*⟪e,x⟫ - δ*M) :
    δ*(M-F y) < ⟪e,x⟫*(c-2*⟪e,p⟫) := by
  have hh := hp x (mem_univ _)
  rw [show x-y = (2*⟪e,x⟫) • e by rw [hy,sub_sub_cancel],real_inner_smul_right,
    real_inner_comm e p] at hh
  linarith

end P21481
