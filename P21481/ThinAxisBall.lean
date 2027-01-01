import P21481.ThinLimitBall
import P21481.ProjectedBallUnscale
import P21481.NormalizedSectionThin
import P21481.ProjectedBallAxisLower
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise

theorem thin_axis_ball {d : ℕ} [NeZero d] (k : Fin d)
    (L : ℕ → E ≃ₗ[ℝ] E) (p : ∀ n, PrincipalFrame (L n) d)
    (S : ℕ → Set E) (a : ℕ → E) {B : ℝ} (hb : 0 < B)
    (hs : ∀ n, Bornology.IsBounded (S n))
    (hi : ∀ n, closedBall (a n) 1 ⊆ L n ⁻¹' S n)
    (ho : ∀ n, L n ⁻¹' S n ⊆ closedBall 0 B)
    (hr : Tendsto (fun n => (p n).l k / (p n).l 0) atTop (𝓝 0))
    {K : NonemptyCompacts E} {A : ℕ → NonemptyCompacts E}
    (he : ∀ n, (A n : Set E) = (diam (S n))⁻¹ • S n)
    (ha : Tendsto A atTop (𝓝 K)) (hc : ∀ n, Convex ℝ (A n : Set E))
    (hm : k.val ≤ Module.finrank ℝ (Submodule.span ℝ (K : Set E)))
    (hball : Module.finrank ℝ (Submodule.span ℝ (K : Set E)) = k.val →
      (K : Set E) = (Submodule.span ℝ (K : Set E)).subtype '' closedBall 0 (1/2)) :
    Module.finrank ℝ (Submodule.span ℝ (K : Set E)) = k.val ∧
    ∀ᶠ n in atTop, (closedBall 0 ((1/4) * diam (S n)) ⊆
      (longPlane (p n).w k.val).orthogonalProjectionOnto '' S n) ∧
      ∀ i < k, (1/4) * diam (S n) ≤ B * (p n).l i := by
  have hd : Tendsto (fun n => B * ((p n).l k / (p n).l 0)) atTop (𝓝 0) := by
    simpa using hr.const_mul B
  obtain ⟨heq,hg⟩ := thin_limit_ball ha hc (fun n => longPlane (p n).w k.val)
    (fun n => long_plane_rank _ k) hd (by
      intro n
      rw [he]
      exact normalized_section_thin (p n) k (hs n) hb (hi n) (ho n)) hm hball
  refine ⟨heq,?_⟩
  filter_upwards [hg] with n hn
  rw [he] at hn
  have hp := ((p n).pos 0).trans_le (axis_le_diameter (p n) (hs n) (hi n))
  have ht := projected_ball_unscale _ hp hn
  exact ⟨ht,projected_ball_axis_lower (p n) k (by positivity) (ho n) ht⟩

end P21481
