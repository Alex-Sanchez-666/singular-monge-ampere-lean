import P21481.BallRankSurjective
import P21481.FullDualSections
import P21481.RadialSublevel
import P21481.ModelRadial
import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem model_radial_sections {d : ℕ} (hd : 0 < d) {ω : ℝ} (hω : 0 < ω) :
    ConvexOn ℝ (univ : Set E) (modelRadial d ω) ∧
    (∀ x : E, 0 ≤ modelRadial d ω x) ∧ modelRadial d ω (0:E) = 0 ∧
    ∀ v > 0, sectionAt univ (modelRadial (E := E) d ω) v =
      closedBall 0 ((((d:ℝ)+1)/ω) ^ ((d:ℝ)+1)⁻¹ * v ^ ((d:ℝ)+1)⁻¹) := by
  cases d with
  | zero => omega
  | succ n =>
    let G := fun y : E => ω * ballInverse n y
    have hsurj (x : E) : ∃ y, ω • ballRank n y = x := by
      obtain ⟨y,hy⟩ := ball_rank_surjective n (ω⁻¹ • x)
      exact ⟨y,by rw [hy,smul_inv_smul₀ hω.ne']⟩
    have hf : modelRadial (E := E) (n+1) ω = entireDual G := by
      funext x
      obtain ⟨y,rfl⟩ := hsurj x
      exact (model_radial_at_rank n hω y).trans (entireDual_eq (scaled_ball_slope n hω y)).symm
    have hh : ∀ x, ∃ y, x ∈ slopes univ G y := by
      intro x
      obtain ⟨y,rfl⟩ := hsurj x
      exact ⟨y,scaled_ball_slope n hω y⟩
    obtain ⟨hc,hn,h0,hs⟩ := full_dual_sections (G := G) (by simp [G,ballInverse])
      (fun y => by unfold G ballInverse; positivity) (fun y => ⟨_,scaled_ball_slope n hω y⟩) hh
    rw [hf]
    refine ⟨hc,hn,h0,?_⟩
    intro v hv
    rw [hs,show (↑(n+1:ℕ):ℝ)+1 = (n:ℝ)+2 by push_cast; ring]
    exact radial_sublevel n hω hv

end P21481
