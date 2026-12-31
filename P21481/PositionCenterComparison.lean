import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem position_center_comparison (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hp : 0 < c)
    (a m : E) (b : ℝ) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let W := fun y => ENNReal.ofReal (Real.exp (-(g y^b)))
    (∫⁻ θ : sphere (0:E) 1, ENNReal.ofReal (‖gradient h θ - m‖^2 / h θ) ∂μ.toSphere) ≤
      (∫⁻ θ : sphere (0:E) 1, ENNReal.ofReal (‖gradient h θ - a‖^2 / h θ) ∂μ.toSphere) →
    (∫⁻ y, W y * ENNReal.ofReal (‖(g y)⁻¹ • y - m‖^2) ∂μ.withDensity w) ≤
      ∫⁻ y, W y * ENNReal.ofReal (‖(g y)⁻¹ • y - a‖^2) ∂μ.withDensity w := by
  intro h g W hl
  let f := fun t : ℝ => ENNReal.ofReal (Real.exp (-(t^b)))
  have ht : Measurable f := by unfold f; fun_prop
  have heq (z : E) :
      (∫⁻ y, W y * ENNReal.ofReal (‖(g y)⁻¹ • y - z‖^2) ∂μ.withDensity w) =
        c * (sphereFactor μ * ((∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(d-1)) * f t ∂volume) *
        (ENNReal.ofReal (((d:ℝ)+1)*d) * ∫⁻ θ : sphere (0:E) 1,
          ENNReal.ofReal (‖gradient h θ - z‖^2 / h θ) ∂μ.toSphere))) := by
    have hu : Measurable (fun θ => ‖gradient h θ - z‖^2) :=
      ((gradient_measurable h).sub measurable_const).norm.pow_const 2
    refine Eq.trans ?_ (joint_angular_test μ K ho hc hw hm hd hg he hn hp ht hu)
    apply lintegral_congr_ae
    filter_upwards [homogeneous_pair_ae μ K ho hc hw hm hd hg he] with y hy
    have hz : (g y)⁻¹ • y = gradient h (polarUnit (gradient G y)) :=
      (congrArg (fun v => (g y)⁻¹ • v) hy.2.2.2.2.1).trans (inv_smul_smul₀ hy.2.2.1.ne' _)
    rw [hz]
  rw [heq m,heq a]
  gcongr

end P21481
