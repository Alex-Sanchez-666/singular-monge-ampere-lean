import P21481.DirectionPositiveAE
import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem support_positive_sphere_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) :
    ∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere, 0 < bodyGain K (θ:E) 0 := by
  have hH := (bodyGain_rank_continuous K 0).measurable
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  apply direction_positive_ae μ hH
  have h : ∀ᵐ x ∂(μ.withDensity w).map (gradient G), 0 < bodyGain K (polarUnit x) 0 := by
    apply (ae_map_iff (gradient_measurable G).aemeasurable
      (measurableSet_lt measurable_const (hH.comp hu))).mpr
    filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
    exact hy.2.2.2.1
  rw [hm,ae_iff,Measure.smul_apply,smul_eq_mul] at h
  exact ae_iff.mpr ((mul_eq_zero.mp h).resolve_left hp.ne')

end P21481
