import P21481.JointAngularTest
import P21481.GaugeEnergyScalar
import P21481.AngularVarianceIntegrable
import P21481.JointGaugeSplit
import P21481.GaugeMassIntegral
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]




theorem joint_position_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c)
    (alex : AlexandrovExpansion μ) (m : E) {b : ℝ} (hb : 0 < b)
    (hf : (∫⁻ θ, ENNReal.ofReal ((bodyGain K (θ:E) 0)⁻¹) ∂μ.toSphere) ≠ ∞) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
      ENNReal.ofReal (‖(g y)⁻¹ • y - m‖^2) ∂μ.withDensity w) =
      c * (sphereFactor μ * (ENNReal.ofReal (gaugeMass d b) *
        (ENNReal.ofReal (((d:ℝ)+1)*d) * ENNReal.ofReal
          (∫ θ : sphere (0:E) 1, ‖gradient h θ - m‖^2 / h θ ∂μ.toSphere)))) := by
  intro h g
  have hs := support_positive_sphere_ae μ K ho hc hw hm hd hg he hp
  have hi := angular_variance_integrable μ alex K m hs hf
  have hu : Measurable (fun θ => ‖gradient h θ - m‖^2) :=
    ((gradient_measurable h).sub measurable_const).norm.pow_const 2
  have ht : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t^b)))) := by fun_prop
  have hj := joint_angular_test μ K ho hc hw hm hd hg he hn hp ht hu
  rw [gauge_mass_integral hn hb,← ofReal_integral_eq_lintegral_ofReal hi
    (hs.mono fun θ hθ => div_nonneg (sq_nonneg _) hθ.le)] at hj
  refine Eq.trans ?_ hj
  apply lintegral_congr_ae
  filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
  have hz : (g y)⁻¹ • y = gradient h (polarUnit (gradient G y)) := by
    exact (congrArg (fun z => (g y)⁻¹ • z) hy.2.2.2.2.1).trans
      (inv_smul_smul₀ hy.2.2.1.ne' _)
  rw [hz]

end P21481
