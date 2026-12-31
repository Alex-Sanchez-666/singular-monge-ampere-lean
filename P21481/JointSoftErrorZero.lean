import P21481.SoftErrorIntegral
import P21481.JointInversePowerFinite
import P21481.PowerSlopeFromHeight
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]


theorem joint_soft_error_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c) (hc' : c ≠ ∞)
    (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    {b : ℝ} (hb : 1 < b) (hbd : b < d)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) (ht : Tendsto η atTop (𝓝[>] 0)) :
    let g := gauge (K:Set E)
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal
      (Real.exp (-(g y ^ b)) * softRadialError b (η n) (g y)) ∂μ.withDensity w)
        atTop (𝓝 0) := by
  classical
  intro g
  let r := D.piecewise g (fun _ => 0)
  have hg' : ConvexOn ℝ D g := by
    simpa [g] using gauge_power_convex K ho hc hd hg he (b := 1) le_rfl
  have hr : Measurable r :=
    (hg'.continuousOn ho).measurable_piecewise continuousOn_const ho.measurableSet
  have heq : g =ᵐ[μ.withDensity w] r := by
    filter_upwards [transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y hy
    simp [r,hy.1]
  have hpos : ∀ᵐ y ∂μ.withDensity w, 0 < r y := by
    filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he,heq] with y hy hy'
    rw [← hy']
    exact hy.2.2.1
  have hi := joint_inverse_power_finite μ K ho hc hw hm hd hg he hn hp hc' hf
    (by linarith : 0 < b) hbd
  have hf' : (∫⁻ y, ENNReal.ofReal (Real.exp (-(r y ^ b)) *
      (1 / (b*r y^b))) ∂μ.withDensity w) ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr_ae ?_) hi
    filter_upwards [heq] with y hy
    rw [← hy]
  refine (soft_error_integral _ hr hpos hb hf' hη ht).congr' (Eventually.of_forall fun n => ?_)
  apply lintegral_congr_ae
  filter_upwards [heq] with y hy
  rw [hy]

end P21481
