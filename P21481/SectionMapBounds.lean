import P21481.SectionPullbackTwice
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem section_map_bounds {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∀ r > (0:ℝ), ∀ L : E ≃ₗ[ℝ] E,
    (∀ w, a*‖w‖^2 ≤ (3/4*(A*r^2))*‖L w‖^2 ∧ (3/4*(A*r^2))*‖L w‖^2 ≤ b*‖w‖^2) →
    (∀ w, ‖L w‖ ≤ P/r * ‖w‖) ∧ ∀ w, ‖L.symm w‖ ≤ Q*r * ‖w‖ := by
  let P := Real.sqrt (4*b/(3*A))
  let Q := Real.sqrt (3*A/(4*a))
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨P,hp,Q,hq,?_⟩
  intro r hr L h
  constructor
  · intro w
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,div_pow,show P^2 = 4*b/(3*A) from Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith [(h w).2]
  intro w
  have hh := (h (L.symm w)).1
  rw [L.apply_symm_apply] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,show Q^2 = 3*A/(4*a) from Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

end P21481
