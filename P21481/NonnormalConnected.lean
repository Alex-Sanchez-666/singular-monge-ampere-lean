import P21481.NormalCollapse
import Mathlib.Analysis.Convex.PathConnected
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

omit [FiniteDimensional ℝ E] in
theorem nonnormal_connected {C : Set E} (hc : C.Nonempty)
    (he : ‖e‖ = 1) (hp : ∀ z ∈ C, 0 < ⟪e,z⟫) :
    IsPreconnected (ball (0:E) 1 \ outerNormals C 0) := by
  let p := (1/2:ℝ) • e
  have hb : p ∈ ball (0:E) 1 := by
    rw [mem_ball_zero_iff]
    simp [p,norm_smul,he]
    norm_num
  have hpos : ∀ z ∈ C, 0 < ⟪p,z⟫ := by
    intro z hz
    rw [show p = (1/2:ℝ) • e from rfl,real_inner_smul_left]
    exact mul_pos (by norm_num) (hp z hz)
  have hm : p ∈ ball (0:E) 1 \ outerNormals C 0 := by
    refine ⟨hb,fun hn => ?_⟩
    obtain ⟨z,hz⟩ := hc
    have h := hn z hz
    rw [sub_zero] at h
    exact (hpos z hz).not_ge h
  suffices StarConvex ℝ p (ball (0:E) 1 \ outerNormals C 0) from
    (this.isPathConnected hm).isConnected.isPreconnected
  intro y hy s t hs ht hst
  refine ⟨convex_ball _ _ hb hy.1 hs ht hst,fun hn => ?_⟩
  have h : ¬ ∀ z ∈ C, ⟪y,z-0⟫ ≤ 0 := hy.2
  push Not at h
  obtain ⟨z,hz,hz'⟩ := h
  have hle := hn z hz
  rw [sub_zero] at hz'
  rw [sub_zero,inner_add_left,real_inner_smul_left,real_inner_smul_left _ _ t] at hle
  have h1 := hpos z hz
  rcases hs.eq_or_lt with h|h
  · have : 0 < t := by linarith
    exact hle.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg hs h1.le) (mul_pos this hz'))
  exact hle.not_gt (add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg ht hz'.le))
end P21481
