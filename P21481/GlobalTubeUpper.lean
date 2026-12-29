import P21481.ContactTube
import P21481.RadialDecay
import P21481.ProjectedVolume
import P21481.TubeParallelSlopes
import P21481.TubeSlopeNorm
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable {u : E → ℝ} {θ : E}

theorem global_tube_upper (K : Submodule ℝ E) (hc : ConvexOn ℝ univ u)
    (hn : ∀ z, 0 ≤ u z) {a : ℝ} (ha : 0 < a)
    (hz : ∀ v : K, ‖v‖ ≤ 2*a → ∀ t : ℝ, 0 ≤ t → u (t • (θ + (v:E))) = 0)
    {b : ℝ} (hba : b ≤ a) (hb1 : b ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      μ (slopeImage univ u (contactTube K θ b R)) ≠ ⊤ ∧
      μ.real (slopeImage univ u (contactTube K θ b R)) ≤ C * (ε/R)^Module.finrank ℝ K := by
  obtain ⟨M,_,H⟩ := tube_slope_norm_bound K hc hn ha hz
  refine ⟨μ.real (closedBall (0:E) (M+1)),measureReal_nonneg,?_⟩
  intro ε hε
  filter_upwards [tube_parallel_slopes K hc hn ha hz hε,eventually_gt_atTop (0:ℝ)]
    with R ht hr
  apply projected_volume μ K (div_pos hε hr)
  rintro y ⟨x,hx,hy⟩
  obtain ⟨z,hz',v,hv,rfl⟩ := contactTube_coordinates hx
  have hZ := closedBall_subset_closedBall hb1 hz'
  exact ⟨H R hr.le z hZ v (hv.trans hba) y hy,ht z hZ v (hv.trans hba) y hy⟩
end P21481
