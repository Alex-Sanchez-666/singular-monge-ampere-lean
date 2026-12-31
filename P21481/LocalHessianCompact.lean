import P21481.CompactModulusSubsequence
import P21481.IdentifyHessianLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_hessian_compact {x : E} {s : ℝ} (hs : 0 < s)
    {u : ℕ → E → ℝ} {Z : E → ℝ} {C : ℝ}
    (hu : ∀ i y, y ∈ ball x s → ContDiffAt ℝ 2 (u i) y ∧
      ‖gradient (u i) y‖ ≤ C ∧ ‖fderiv ℝ (gradient (u i)) y‖ ≤ C ∧
      ∀ z ∈ ball x s, ‖fderiv ℝ (gradient (u i)) y - fderiv ℝ (gradient (u i)) z‖ ≤
        C * Real.sqrt ‖y-z‖)
    (hz : ∀ y ∈ ball x s, Tendsto (fun i => u i y) atTop (𝓝 (Z y))) :
    ContDiffAt ℝ 2 Z x ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => fderiv ℝ (gradient (u (φ i))) x) atTop
        (𝓝 (fderiv ℝ (gradient Z) x)) := by
  let S := closedBall x (s/2)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hi : S ⊆ ball x s := closedBall_subset_ball (half_lt_self hs)
  let G := fun i => gradient (u i)
  let H := fun i => fderiv ℝ (G i)
  obtain ⟨g,φ,hφ,_,hg⟩ := compact_modulus_subsequence hc G
    (fun i y hy => (hu i y (hi hy)).2.1) (fun t => C*t) (by fun_prop) (by simp) (by
      intro i y hy z hz'
      rw [dist_eq_norm,dist_eq_norm]
      exact (convex_ball x s).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (gradient_c_one (hu i w hw).1).differentiableAt one_ne_zero)
        (fun w hw => (hu i w hw).2.2.1) (hi hz') (hi hy))
  obtain ⟨h,ψ,hψ,ch,hh⟩ := compact_modulus_subsequence hc (H ∘ φ)
    (fun i y hy => (hu (φ i) y (hi hy)).2.2.1) (fun t => C * Real.sqrt t)
    (by fun_prop) (by simp) (by
      intro i y hy z hz'
      rw [dist_eq_norm,dist_eq_norm]
      exact (hu (φ i) y (hi hy)).2.2.2 z (hi hz'))
  have hg' : TendstoUniformlyOn (fun i => G (φ (ψ i))) g atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
  have hi' : ball x (s/2) ⊆ S := ball_subset_closedBall
  obtain ⟨hd,he⟩ := identify_hessian_limit (u := u ∘ φ ∘ ψ) (Z := Z) isOpen_ball
    (fun i y hy => (hu (φ (ψ i)) y (hi (hi' hy))).1)
    (fun y hy => (hz y (hi (hi' hy))).comp (hφ.comp hψ).tendsto_atTop)
    (hg'.mono hi') (hh.mono hi') (ch.mono hi') x (mem_ball_self (half_pos hs))
  refine ⟨hd,φ ∘ ψ,hφ.comp hψ,?_⟩
  rw [he]
  exact hh.tendsto_at (hi' (mem_ball_self (half_pos hs)))

end P21481
