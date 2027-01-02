import P21481.SectionCubicError
import P21481.SectionSummableQuotients
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


def SectionHessianControl (u : E → ℝ) (B q : ℝ) : Prop :=
  (∀ y ∈ closedBall (0:E) q, ContDiffAt ℝ 2 u y) ∧
  ∀ y ∈ closedBall (0:E) q,
    ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) 0‖ ≤ B*q

theorem section_hessian_test {B q : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hu : SectionHessianControl u B q) :
    SectionQuadraticTest u (fderiv ℝ (gradient u) 0) (2*B) q := by
  refine ⟨local_hessian_symm (hu.1 0 (mem_closedBall_self hq.le)),?_⟩
  intro y hy
  have hx : ‖q • y‖ = q := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq,hy,mul_one]
  have hp := section_cubic_error hq hB hu.1 hu.2 _ hx
  have hn := section_cubic_error hq hB hu.1 hu.2 (-(q • y)) (by rwa [norm_neg])
  simp only [inner_neg_right,map_neg,inner_neg_left,neg_neg,map_smul,
    real_inner_smul_left,real_inner_smul_right] at hp hn
  rw [abs_le] at hp hn ⊢
  constructor <;> linarith

variable [MeasurableSpace E] (μ : Measure E)

theorem section_pair_hessian_control {v : E → ℝ} {k m M q e : ℝ} (hq : 0 < q)
    (hp : SectionQuotientPair μ x D A u v k h r m M q e) :
    ∃ L : E ≃ₗ[ℝ] E,
      let T := cutChart L (-L x)
      let d := (Module.finrank ℝ E:ℝ)
      let t := volumeFactor L ^ (2/d)
      let U := fun y => t * u (T.symm y)
      let V := fun y => t * v (T.symm y)
      T x = 0 ∧ ball (0:E) r ⊆ T '' A ∧ T '' A ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*d+1) ∧
      m ≤ t*h ∧ t*h ≤ M ∧ FrozenSectionModel μ (T '' D) U k ∧
      FrozenSectionModel μ (T '' A) V k ∧
      ∀ B : ℝ, 0 ≤ B → SectionHessianControl U B q → SectionHessianControl V B q →
        ‖fderiv ℝ (gradient U) 0 - fderiv ℝ (gradient V) 0‖ ≤ e + 2*(2*B)*q := by
  obtain ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,_,he⟩ := hp
  refine ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,?_⟩
  intro B hB hU hV
  exact he (2*B) (by positivity) _ _ (section_hessian_test hq hB hU)
    (section_hessian_test hq hB hV)
end P21481
