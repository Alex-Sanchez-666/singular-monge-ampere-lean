import P21481.JointSoftErrorZero
import P21481.PositionFatou
import P21481.SoftPositionTendsto
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]


theorem soft_position_limit (μ : Measure E) [μ.IsAddHaarMeasure]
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
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) (ht : Tendsto η atTop (𝓝[>] 0))
    {m : ℕ → E} {p : E} (hmp : Tendsto m atTop (𝓝 p))
    {A C : ℝ≥0∞} (hC : C ≠ ∞) :
    let g := gauge (K:Set E)
    let W := fun y => ENNReal.ofReal (Real.exp (-(g y^b)))
    (∀ n, (∫⁻ y, W y * ENNReal.ofReal (‖(g y + η n)⁻¹ • y - m n‖^2) ∂μ.withDensity w) ≤
      A + C * ∫⁻ y, ENNReal.ofReal (Real.exp (-(g y^b)) * softRadialError b (η n) (g y))
        ∂μ.withDensity w) →
    (∫⁻ y, W y * ENNReal.ofReal (‖(g y)⁻¹ • y - p‖^2) ∂μ.withDensity w) ≤ A := by
  classical
  intro g W hl
  have hlim := joint_soft_error_zero μ K ho hc hw hm hd hg he hn hp hc' hf hb hbd hη ht
  refine position_fatou (μ.withDensity w)
    (F := fun n y => W y * ENNReal.ofReal (‖(g y + η n)⁻¹ • y - m n‖^2))
    ?_ ?_ hC hlim hl
  · intro n
    let r := D.piecewise g (fun _ => 0)
    have hg' : ConvexOn ℝ D g := by
      simpa [g] using gauge_power_convex K ho hc hd hg he (b := 1) le_rfl
    have hr : Measurable r :=
      (hg'.continuousOn ho).measurable_piecewise continuousOn_const ho.measurableSet
    have hu : Measurable (fun y => ENNReal.ofReal (Real.exp (-(r y^b))) *
        ENNReal.ofReal (‖(r y + η n)⁻¹ • y - m n‖^2)) := by fun_prop
    apply hu.aemeasurable.congr
    filter_upwards [transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y hy
    simp [r,hy.1,W]
  · filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
    exact soft_position_tendsto ht hmp y hy.2.2.1 b

end P21481
