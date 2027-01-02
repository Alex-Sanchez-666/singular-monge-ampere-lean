import P21481.RankBallAscoli
import P21481.RankLocalLipschitz
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}


theorem rank_subsequence (F : ℕ → E → ℝ)
    (hc : ∀ n, ConvexOn ℝ (ball (0:E) 1) (F n))
    (hz : ∀ n, F n 0 = 0)
    (hb : ∀ r : ℝ, r < 1 → ∃ L > (0:ℝ), ∀ n x, ‖x‖ ≤ r →
      ∀ p ∈ slopes (ball 0 1) (F n) x, ‖p‖ ≤ L) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ u : E → ℝ,
      ConvexOn ℝ (ball (0:E) 1) u ∧ u 0 = 0 ∧
      ∀ x ∈ ball (0:E) 1, Tendsto (fun n => F (φ n) x) atTop (𝓝 (u x)) := by
  classical
  let G (n : ℕ) (x : ball (0:E) 1) := F n x.val
  have he : Equicontinuous G := by
    intro x
    obtain ⟨r,hx,hr⟩ := exists_between (mem_ball_zero_iff.mp x.property)
    obtain ⟨L,hL,h⟩ := hb r hr
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hm : ∀ᶠ y : ball (0:E) 1 in 𝓝 x, ‖y.val‖ < r :=
      continuous_subtype_val.norm.continuousAt.eventually (gt_mem_nhds hx)
    filter_upwards [hm,ball_mem_nhds x (div_pos hε hL)] with y hy hd
    intro i
    rw [dist_comm]
    apply (rank_local_lipschitz (hc i) hr (h i) hy.le hx.le).trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp (mem_ball.mp hd)
  have hk (x : ball (0:E) 1) : ∃ Q, IsCompact Q ∧ ∀ i, G i x ∈ Q := by
    have hr := mem_ball_zero_iff.mp x.property
    obtain ⟨L,_,h⟩ := hb _ hr
    refine ⟨closedBall 0 (L * ‖x.val‖),isCompact_closedBall _ _,?_⟩
    intro i
    have hi := rank_local_lipschitz (hc i) hr (h i) (le_refl ‖x.val‖)
      (show ‖(0:E)‖ ≤ ‖x.val‖ by simp)
    rw [hz,dist_zero_right,dist_zero_right] at hi
    exact mem_closedBall_zero_iff.mpr hi
  obtain ⟨f,φ,hφ,ht⟩ := rank_ball_ascoli G he hk
  let u (x : E) := if h : x ∈ ball (0:E) 1 then f ⟨x,h⟩ else 0
  have h (x : E) (hx : x ∈ ball (0:E) 1) :
      Tendsto (fun n => F (φ n) x) atTop (𝓝 (u x)) := by
    unfold u
    rw [dite_eq_left hx]
    exact ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (⟨x,hx⟩ : ball (0:E) 1))
  refine ⟨φ,hφ,u,rank_limit_convex (F := F ∘ φ) (fun n => hc _) h,?_,h⟩
  have ht0 := h 0 (mem_ball_self zero_lt_one)
  simp only [hz] at ht0
  exact tendsto_nhds_unique ht0 tendsto_const_nhds
end P21481
