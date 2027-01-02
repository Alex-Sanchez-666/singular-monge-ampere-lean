import P21481.ConvexSupport
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u v : E → ℝ}

theorem common_slope_closure [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hu : ConvexOn ℝ (ball (0:E) 1) u) (hv : ConvexOn ℝ (ball (0:E) 1) v)
    (he : gradient u =ᵐ[rankLaw μ] gradient v) {x : E} (hx : x ∈ ball (0:E) 1) :
    ∃ y ∈ slopes (ball 0 1) u x, y ∈ slopes (ball 0 1) v x := by
  let C := {z : E | ∃ y ∈ slopes (ball 0 1) u z, y ∈ slopes (ball 0 1) v z}
  have h : ∀ᵐ z ∂μ, z ∈ ball (0:E) 1 → z ∈ C := by
    apply (haar_ac_radial μ).ae_le
    apply ae_imp_of_ae_restrict
    filter_upwards [gradient_selection μ hu,gradient_selection μ hv,he] with z hz hw heq
    exact ⟨_,hz,heq.symm ▸ hw⟩
  have hd : x ∈ closure C :=
    closure_mono (fun z hz => hz.2 hz.1)
      (isOpen_ball.inter_closure ⟨hx,(Measure.dense_of_ae h) x⟩)
  obtain ⟨a,ha,ha1⟩ := exists_between (show ‖x‖ < 1 by simpa using hx)
  let K := closedBall (0:E) a
  let T := slopeRegion (slopes (ball (0:E) 1) u) a
  have hK : K ⊆ ball (0:E) 1 := closedBall_subset_ball ha1
  let G := fun f : E → ℝ => {p : E × E | p.2 ∈ restrictedSlopes K (ball 0 1) f p.1}
  have hg : IsClosed (G u ∩ G v) :=
    (isClosed_restrictedSlopes_graph isClosed_closedBall
      ((hu.continuousOn isOpen_ball).mono hK)).inter
        (isClosed_restrictedSlopes_graph isClosed_closedBall ((hv.continuousOn isOpen_ball).mono hK))
  have hp := (((isCompact_closedBall (0:E) a).prod
    (unitBall_slopeRegion_compact hu ha1)).inter_right hg).image continuous_fst
  have hm : x ∈ Prod.fst '' ((K ×ˢ T) ∩ (G u ∩ G v)) := by
    apply closure_minimal _ hp.isClosed
      (isOpen_ball.inter_closure (show x ∈ ball (0:E) a ∩ closure C from ⟨by simpa using ha,hd⟩))
    rintro z ⟨hz,y,hy,hw⟩
    have hk : z ∈ K := ball_subset_closedBall hz
    exact ⟨(z,y),⟨⟨hk,z,by simpa [K] using hk,hy⟩,⟨hk,hy⟩,hk,hw⟩,rfl⟩
  obtain ⟨⟨z,y⟩,hz,rfl⟩ := hm
  exact ⟨y,hz.2.1.2,hz.2.2.2⟩
end P21481
