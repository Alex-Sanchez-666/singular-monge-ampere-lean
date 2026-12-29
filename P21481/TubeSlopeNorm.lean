import P21481.Graph
import P21481.UniformRayDrop
import P21481.Support
open Filter Metric Set Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {θ : E}

theorem tube_slope_norm_bound (K : Submodule ℝ E) (hc : ConvexOn ℝ univ u)
    (hn : ∀ z, 0 ≤ u z) {a : ℝ} (ha : 0 < a)
    (hz : ∀ v : K, ‖v‖ ≤ 2*a → ∀ t : ℝ, 0 ≤ t → u (t • (θ + (v:E))) = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 ≤ R → ∀ z ∈ closedBall (0:E) 1, ∀ v : K, ‖v‖ ≤ a →
      ∀ y ∈ slopes univ u (z+(2*R) • θ+R • (v:E)), ‖y‖ ≤ M := by
  obtain ⟨M,hM,H⟩ := ((isCompact_closedBall (0:E) 2).image_of_continuousOn
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))).isBounded.exists_pos_norm_le
  refine ⟨M,hM,?_⟩
  intro R hR z hZ v hv y hy
  let x := z+(2*R) • θ+R • (v:E)
  have ho (w : E) (hw : w ∈ closedBall x 1) : u w - u x ≤ M := by
    have hl : z+(w-x) ∈ closedBall (0:E) 2 := by
      rw [mem_closedBall,dist_zero_right]
      have h1 : ‖z‖ ≤ 1 := by simpa using hZ
      have h2 : ‖w-x‖ ≤ 1 := by simpa [dist_eq_norm] using hw
      linarith [norm_add_le z (w-x)]
    have hθ : ∀ t : ℝ, 0 ≤ t → u (t • θ) = 0 := by
      simpa using hz 0 (by simp; linarith)
    have h₁ := translate_zero_ray hc hθ (z+(w-x)) hR
    have h₂ := translate_zero_ray hc (hz v (by linarith)) (z+(w-x)+R • θ) hR
    rw [show z+(w-x)+R • θ+R • (θ+(v:E)) = w by unfold x; module] at h₂
    have h3 : |u (z+(w-x))| ≤ M := by simpa using H _ ⟨_,hl,rfl⟩
    linarith [hn x,(abs_le.mp h3).2]
  simpa using slope_norm_le_osc_div one_pos hM.le (subset_univ _) ho hy
end P21481
