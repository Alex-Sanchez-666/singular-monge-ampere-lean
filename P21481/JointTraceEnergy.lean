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




theorem joint_trace_energy (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c)
    {b : ℝ} (hb : 0 < b) (hbd : b < d) {T : E → ℝ} (ht : Measurable T)
    (htp : ∀ x, 0 ≤ T x) (hti : Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let u := fun y => polarUnit (gradient G y)
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
      ENNReal.ofReal (h (u y) / (b * g y ^ b) * T (u y)) ∂μ.withDensity w) =
      c * (sphereFactor μ * (ENNReal.ofReal (gaugeMass d b / ((d:ℝ)-b)) *
        (ENNReal.ofReal (((d:ℝ)+1)*d) * ENNReal.ofReal
          (∫ θ : sphere (0:E) 1, T θ ∂μ.toSphere)))) := by
  intro h g u
  have hs := support_positive_sphere_ae μ K ho hc hw hm hd hg he hp
  have hu : Measurable (fun θ => h θ * T θ) := (bodyGain_rank_continuous K 0).measurable.mul ht
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal
      (Real.exp (-(t^b)) * (1 / (b*t^b)))) := by fun_prop
  have hj := joint_angular_test μ K ho hc hw hm hd hg he hn hp hf hu
  have ha : (∫⁻ θ : sphere (0:E) 1, ENNReal.ofReal (h θ * T θ / h θ) ∂μ.toSphere) =
      ENNReal.ofReal (∫ θ : sphere (0:E) 1, T θ ∂μ.toSphere) := by
    rw [ofReal_integral_eq_lintegral_ofReal hti (Eventually.of_forall fun θ => htp θ)]
    apply lintegral_congr_ae
    filter_upwards [hs] with θ hθ
    rw [mul_div_cancel_left₀ _ (show h θ ≠ 0 from hθ.ne')]
  rw [gauge_energy_integral hb hbd,ha] at hj
  refine Eq.trans ?_ hj
  apply lintegral_congr_ae
  filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
  exact gauge_energy_scalar hb hy.2.2.1 _

end P21481
