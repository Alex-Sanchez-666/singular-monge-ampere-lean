import P21481.SchauderAverages
import P21481.SchauderScaleError
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)

/-- The derivative is with respect to radius. All data in the bound
are local, and no modulus of continuity of H is assumed. -/
def SchauderKernel (H : E → E →L[ℝ] E) (B J : ℝ) (k : E → ℝ → E → ℝ) : Prop :=
  (∀ x ∈ ball (0:E) (7/8), ∀ r : ℝ, 0 < r → r ≤ (7/8 - ‖x‖)/2 →
    Integrable (k x r) μ ∧ (∫ w, k x r w ∂μ) = 1 ∧
    (∀ w, 0 ≤ k x r w) ∧ (∀ w ∉ closedBall x r, k x r w = 0) ∧
    Integrable (fun w => k x r w • H w) μ ∧
    r^2 * ‖∫ w, k x r w • H w ∂μ‖ ≤ B * J ∧
    ∀ M ≥ (0:ℝ), (∀ w ∈ closedBall x r, ‖H w‖ ≤ M) →
      ∃ v, HasDerivAt (fun t => ∫ w, k x t w • H w ∂μ) v r ∧
        ‖v‖ ≤ (B*M/2) / Real.sqrt r) ∧
  (∀ p ∈ ball (0:E) (1/2), ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
    ‖z-p‖ ≤ r/2 →
    (∫ w, |k z r w - k p r w| ∂μ) ≤ B * (‖z-p‖/r + Real.sqrt r))

theorem schauder_averages_of_kernel {H : E → E →L[ℝ] E} {B J : ℝ}
    {k : E → ℝ → E → ℝ} (hc : ∀ x ∈ ball (0:E) 1, ContinuousAt H x)
    (hk : SchauderKernel μ H B J k) : SchauderAverages μ H B J k := by
  refine ⟨?_,hk.2⟩
  intro x hx r hr hs
  obtain ⟨hi,hm,_,hz,hj,hb,_⟩ := hk.1 x hx r hr hs
  refine ⟨hi,hm,hz,hj,hb,?_⟩
  intro M hM hu
  have ht := schauder_shrink μ (k:=k x) hr
    (hc x (ball_subset_ball (by norm_num : (7/8:ℝ) ≤ 1) hx)) (by
      intro t h
      obtain ⟨a,b,c,d,e,_⟩ := hk.1 x hx t h.1 (h.2.trans hs)
      exact ⟨a,b,c,d,e⟩)
  have he := schauder_scale_error hr ht (D:=B*M/2) (by
    intro t h
    obtain ⟨_,_,_,_,_,_,hd⟩ := hk.1 x hx t h.1 (h.2.trans hs)
    exact hd M hM (fun w hw => hu w (closedBall_subset_closedBall h.2 hw)))
  exact he.trans_eq (by ring)
end P21481
