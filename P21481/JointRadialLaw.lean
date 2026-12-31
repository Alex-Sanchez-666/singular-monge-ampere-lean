import P21481.JointPush
import P21481.JointRay
import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Joint law in gauge and target direction. The radial exponent uses the
original dimension d, even when the target space has smaller dimension. -/
theorem joint_radial_law (μ : Measure E) [μ.IsAddHaarMeasure]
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
      c * (sphereFactor μ * ∫⁻ θ, ∫⁻ t in Ioi (0:ℝ),
        ENNReal.ofReal (((d+1:ℝ) / bodyGain K θ 0) * d * t^(d-1)) *
          F (t,(θ:E)) ∂volume ∂μ.toSphere) := by
  rw [joint_push μ K ho hc hw hm hd hg he hn hf,
    singular_polar_integral μ _ (jointTest_measurable K d hf)]
  congr 2
  apply lintegral_congr
  intro θ
  exact joint_ray K hn F (by simp)

end P21481
