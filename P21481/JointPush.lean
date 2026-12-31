import P21481.JointTest
import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem joint_push (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) {F : ℝ × E → ℝ≥0∞} (hf : Measurable F) :
    ∫⁻ y, F (gauge (K:Set E) y,polarUnit (gradient G y)) ∂μ.withDensity w =
      c * ∫⁻ x, jointTest K d F x ∂singularRadialMeasure μ := by
  have hj := jointTest_measurable K d hf
  have h := lintegral_map hj (gradient_measurable G) (μ := μ.withDensity w)
  rw [hm,lintegral_smul_measure] at h
  refine Eq.trans (lintegral_congr_ae ?_) h.symm
  filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
  exact (jointTest_recover K hn F hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.2.1).symm

end P21481
