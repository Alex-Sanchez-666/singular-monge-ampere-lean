import P21481.SchauderLocal
import P21481.SchauderWeights
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)

/-- At each center and radius, compare the Hessian to its weighted
average. The last condition measures the change in the weights in L¹. -/
def SchauderAverages (H : E → E →L[ℝ] E) (B J : ℝ) (k : E → ℝ → E → ℝ) : Prop :=
  (∀ x ∈ ball (0:E) (7/8), ∀ r : ℝ, 0 < r → r ≤ (7/8 - ‖x‖)/2 →
    Integrable (k x r) μ ∧ (∫ w, k x r w ∂μ) = 1 ∧
    (∀ w ∉ closedBall x r, k x r w = 0) ∧
    Integrable (fun w => k x r w • H w) μ ∧
    r^2 * ‖∫ w, k x r w • H w ∂μ‖ ≤ B * J ∧
    ∀ M ≥ (0:ℝ), (∀ w ∈ closedBall x r, ‖H w‖ ≤ M) →
      ‖H x - ∫ w, k x r w • H w ∂μ‖ ≤ B * Real.sqrt r * M) ∧
  (∀ p ∈ ball (0:E) (1/2), ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
    ‖z-p‖ ≤ r/2 →
    (∫ w, |k z r w - k p r w| ∂μ) ≤ B * (‖z-p‖/r + Real.sqrt r))

theorem schauder_local_of_averages {H : E → E →L[ℝ] E} {B J : ℝ} {k : E → ℝ → E → ℝ}
    (hb : 0 < B) (hj : 0 ≤ J) (hk : SchauderAverages μ H B J k) :
    SchauderLocal H (2*B) J := by
  let A := fun x r => ∫ w, k x r w • H w ∂μ
  constructor
  · intro x hx r hr hs M hm hM
    obtain ⟨_,_,_,_,ha,he⟩ := hk.1 x hx r hr hs
    have ht : ‖H x‖ ≤ B * Real.sqrt r * M + ‖A x r‖ :=
      (norm_le_norm_sub_add (H x) (A x r)).trans (add_le_add_left (he M hm hM) _)
    change r^2 * ‖A x r‖ ≤ B * J at ha
    linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg r),mul_nonneg hb.le hj,
      show 0 ≤ B * Real.sqrt r * r^2 * M by positivity]
  intro M hm hM p hp z r hr hr' hz D hd hD
  have hp' := mem_ball_zero_iff.mp hp
  have hz' : ‖z‖ ≤ r/2 + ‖p‖ := by
    have h := dist_triangle z p 0
    rw [dist_zero_right,dist_zero_right,dist_eq_norm] at h
    linarith
  obtain ⟨hf,hf1,hf0,hi,_,he⟩ := hk.1 z (mem_ball_zero_iff.mpr (by linarith)) r hr (by linarith)
  obtain ⟨hg,hg1,hg0,hj',_,he'⟩ := hk.1 p (mem_ball_zero_iff.mpr (by linarith)) r hr (by linarith)
  have hsub : closedBall z r ⊆ closedBall p (2*r) := by
    intro w hw
    have h := dist_triangle w z p
    rw [← dist_eq_norm] at hz
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hw]
  have hsub' : closedBall p r ⊆ closedBall p (2*r) :=
    closedBall_subset_closedBall (by linarith)
  have hbig : closedBall p (2*r) ⊆ closedBall (0:E) (3/4) := by
    intro w hw
    rw [mem_closedBall]
    linarith [dist_triangle w p 0,mem_closedBall.mp hw,mem_ball.mp hp]
  have hdiff : ‖A z r - A p r‖ ≤ B * (‖z-p‖/r + Real.sqrt r) * D := by
    refine (schauder_compare_weights μ hf hg (hf1.trans hg1.symm) hi hj' (H p)
      (D:=D) ?_).trans (mul_le_mul_of_nonneg_right (hk.2 p hp z r hr hr' hz) hd)
    intro w hw
    apply hD
    by_contra h
    exact hw ((hf0 w (fun h' => h (hsub h'))).trans (hg0 w (fun h' => h (hsub' h'))).symm)
  have h1 : ‖H z - A z r‖ ≤ B * Real.sqrt r * M := he M hm (fun w h => hM w (hbig (hsub h)))
  have h2 : ‖H p - A p r‖ ≤ B * Real.sqrt r * M := he' M hm (fun w h => hM w (hbig (hsub' h)))
  have ht := dist_triangle (H z) (A z r) (H p)
  have hu := dist_triangle (A z r) (A p r) (H p)
  rw [dist_comm (A p r) (H p)] at hu
  simp only [dist_eq_norm] at ht hu
  linarith [norm_nonneg (A z r - A p r)]
end P21481
