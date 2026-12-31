import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]


theorem joint_gauge_split (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {U : E → ℝ≥0∞} (hu : Measurable U) :
    (∫⁻ y, f (gauge (K:Set E) y) * U (polarUnit (gradient G y)) ∂μ.withDensity w) =
      c * (sphereFactor μ * ((∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(d-1)) * f t ∂volume) *
        ∫⁻ θ : sphere (0:E) 1, ENNReal.ofReal (((d+1:ℝ)/bodyGain K θ 0)*d) * U θ ∂μ.toSphere)) := by
  have hv : Measurable (fun z : ℝ × E => f z.1 * U z.2) := by fun_prop
  have hm' : Measurable (fun θ : sphere (0:E) 1 => bodyGain K θ 0) :=
    (bodyGain_rank_continuous K 0).measurable.comp measurable_subtype_coe
  have ht : Measurable (fun θ : sphere (0:E) 1 =>
      ENNReal.ofReal (((d+1:ℝ)/bodyGain K θ 0)*d) * U θ) := by fun_prop
  refine (joint_radial_law μ K ho hc hw hm hd hg he hn hv).trans ?_
  rw [← lintegral_const_mul _ ht]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [support_positive_sphere_ae μ K ho hc hw hm hd hg he hp] with θ hθ
  exact gauge_ray_split hθ hf (U θ)

end P21481
