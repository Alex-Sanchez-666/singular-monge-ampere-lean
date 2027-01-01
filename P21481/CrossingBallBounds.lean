import P21481.UnitCrossing
import P21481.StrictSectionClosure
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem crossing_ball_bounds (V : Submodule ℝ E)
    {D : Set E} {u : E → ℝ} {H : ℝ}
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure D))
    (hz : (0:E) ∈ D) (h0 : u 0 = 0) (hm : ∀ x ∈ D, u x ≤ H)
    (hf : ∀ x ∈ frontier D, u x = H)
    (hs : ∀ x ∈ D, ∀ y, ‖y‖ = ‖x‖ → ‖V.starProjection y‖ ≤ ‖V.starProjection x‖ →
      y ∈ D ∧ u y ≤ u x)
    {e g : E} (he : e ∈ V) (hg : g ∈ Vᗮ) (he' : ‖e‖ = 1) (hg' : ‖g‖ = 1)
    {r s : ℝ} (hr : UnitCrossing D u e r) (ht : UnitCrossing D u g s) :
    (∀ x ∈ closedBall (0:E) r, x ∈ D ∧ u x ≤ 1) ∧
      {x ∈ closure D | u x ≤ 1} ⊆ closedBall (0:E) s := by
  constructor
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have ha : ‖x‖ • e ∈ D ∧ u (‖x‖ • e) ≤ 1 := by
      rcases hx.eq_or_lt with h|h
      · rw [h]; exact ⟨hr.mem,hr.level.le⟩
      obtain ⟨h1,h2⟩ := ray_below_one hc hz h0 (norm_nonneg x) h hr.mem hr.level.le
      exact ⟨h1,h2.le⟩
    have hn : ‖‖x‖ • e‖ = ‖x‖ := by simp [norm_smul,he']
    have hp : ‖V.starProjection x‖ ≤ ‖V.starProjection (‖x‖ • e)‖ := by
      rw [V.starProjection_eq_self_iff.mpr (V.smul_mem _ he),hn]
      exact V.norm_starProjection_apply_le _
    obtain ⟨h1,h2⟩ := hs _ ha.1 x hn.symm hp
    exact ⟨h1,h2.trans ha.2⟩
  rw [← strict_section_closure hc hu hz h0 one_pos hm hf]
  apply closure_minimal _ isClosed_closedBall
  rintro x ⟨hx,hx'⟩
  have hn : ‖‖x‖ • g‖ = ‖x‖ := by simp [norm_smul,hg']
  have h : V.starProjection g = 0 := by
    have h := Vᗮ.starProjection_eq_self_iff.mpr hg
    rw [V.starProjection_orthogonal_val] at h
    exact sub_eq_self.mp h
  obtain ⟨h1,h2⟩ := hs x hx _ hn (by simp [h])
  rw [mem_closedBall,dist_zero_right]
  exact ht.upper hc hz h0 h1 (h2.trans hx'.le)

end P21481
