import P21481.SectionPullHessian
import P21481.SectionRelativeHessian
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


variable [MeasurableSpace E] (μ : Measure E)

/-- Regularity required only for constant-density solutions in normalized domains. -/
def FrozenHessianBounds (a b r B κ : ℝ) : Prop :=
  ∀ (D : Set E) (u : E → ℝ) (k : ℝ), a ≤ k → k ≤ b →
    ball (0:E) r ⊆ D → D ⊆ ball 0 (2*(Module.finrank ℝ E:ℝ)+1) →
    FrozenSectionModel μ D u k →
    (∀ q : ℝ, 0 < q → q ≤ r/2 → SectionHessianControl u B q) ∧
    ∀ y, κ * ‖y‖^2 ≤ ⟪fderiv ℝ (gradient u) 0 y,y⟫

theorem section_original_increment {v : E → ℝ} {B κ k m M q e : ℝ}
    (hB : 0 ≤ B) (hk : 0 < κ) (hb : FrozenHessianBounds μ a b r B κ)
    (h1 : a ≤ k) (h2 : k ≤ b) (hq : 0 < q) (hr : q ≤ r/2)
    (hp : SectionQuotientPair μ x D A u v k h r m M q e) :
    ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 v x ∧
    ‖fderiv ℝ (gradient u) x - fderiv ℝ (gradient v) x‖ ≤
      ((e + 2*(2*B)*q)/κ)*‖fderiv ℝ (gradient u) x‖ := by
  obtain ⟨L,hz,hi,hs,hd,_,_,hu,hv,he⟩ := section_pair_hessian_control μ hq hp
  have hU := hb _ _ k h1 h2 (hi.trans hs) hd hu
  have hV := hb _ _ k h1 h2 hi (hs.trans hd) hv
  have hcu := hU.1 q hq hr
  have hcv := hV.1 q hq hr
  have ht : 0 < volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ)) := by
    have := volumeFactor_pos L
    positivity
  obtain ⟨hux,hP⟩ := section_pull_hessian L (u:=u) ht hz
    (hcu.1 0 (mem_closedBall_self hq.le))
  obtain ⟨hvx,hQ⟩ := section_pull_hessian L (u:=v) ht hz
    (hcv.1 0 (mem_closedBall_self hq.le))
  exact ⟨hux,hvx,section_relative_hessian L (inv_pos.mpr ht) hk
    (local_hessian_symm hux) (local_hessian_symm hvx) hP hQ hU.2 (he B hB hcu hcv)⟩
end P21481
