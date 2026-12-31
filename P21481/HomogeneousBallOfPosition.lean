import P21481.GaugeCancel
import P21481.GaugeVarianceLimit
import P21481.JointPositionVariance
import P21481.JointTraceEnergy
import P21481.HomogeneousBallOfVariance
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




/-- The position inequality is still a premise. The passage to the angular
bound includes cancellation of the radial factors and the limit at one. -/
theorem homogeneous_ball_of_position (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hfin : c ≠ ∞) (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    (hK : Convex ℝ (K:Set E)) (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let u := fun y => polarUnit (gradient G y)
    ∀ m : E,
      (∀ T : E → ℝ, Measurable T → (∀ x, 0 ≤ T x) →
        Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere →
        (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
          ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
            T θ = LinearMap.trace ℝ E H.toLinearMap) →
        ∀ b : ℝ, 1 < b → b < d →
          (∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
            ENNReal.ofReal (‖(g y)⁻¹ • y - m‖^2) ∂μ.withDensity w) ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
            ENNReal.ofReal (h (u y) / (b * g y ^ b) * T (u y)) ∂μ.withDensity w) →
      Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  intro h g u m hl
  apply homogeneous_ball_of_variance μ alex K ho hc hw hm hd hg he hp hf hK hn hk m
  intro T ht htp hti ha
  apply gauge_variance_limit hn
  intro b hb hbd
  have hb' : 0 < b := by linarith
  have hn' : 0 < d := by omega
  have hr := reciprocal_support_finite μ K ho hc hw hm hd hg he hp hf
  have hv := joint_position_variance μ K ho hc hw hm hd hg he hn' hp alex m hb' hr
  have hE := joint_trace_energy μ K ho hc hw hm hd hg he hn' hp hb' hbd ht htp hti
  have hs : 0 < sphereFactor μ := ENNReal.ofReal_pos.mpr (density_constant_pos μ)
  have hs' : sphereFactor μ ≠ ∞ := ENNReal.ofReal_ne_top
  refine gauge_cancel hp hfin hs hs' hn' hb' hbd ?_ (integral_nonneg fun θ => htp θ)
    (hv.ge.trans ((hl T ht htp hti ha b hb hbd).trans hE.le))
  apply integral_nonneg_of_ae
  filter_upwards [support_positive_sphere_ae μ K ho hc hw hm hd hg he hp] with θ hθ
  exact div_nonneg (sq_nonneg _) hθ.le

end P21481
