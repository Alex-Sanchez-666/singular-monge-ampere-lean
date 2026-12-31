import P21481.AngularTraceEnergy
import P21481.RadialPositionDerivative
import P21481.GaugePowerHessian
import P21481.HomogeneousDualHessian
import P21481.SupportRayExpansion
import P21481.AngularNormalization
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Trace and radial cutoff identities for the actual power potential and
position test on almost every transported pair. -/
theorem angular_trace_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty) {b : ℝ} (hb : 1 < b) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let V := fun z => g z ^ b
    let Z := fun z => (g z)⁻¹ • z
    ∀ᵐ y ∂μ.withDensity w,
      let θ := polarUnit (gradient G y)
      let ρ := g y
      let J := (fderiv ℝ Z y).toLinearMap
      let p := gradient g y
      0 < ρ ∧ 0 < h θ ∧
      ∃ (H C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion h θ (gradient h θ) H ∧
        SecondExpansion V y (gradient V y) C ∧
        (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧ (∀ v, L (C v) = v) ∧
        LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) =
          h θ / (b * ρ^b) * LinearMap.trace ℝ E H.toLinearMap ∧
        ⟪p,L p⟫ = ρ ^ (2-b) / (b * (b-1)) ∧ J (L p) = 0 := by
  intro h g V Z
  have hV : ConvexOn ℝ D V := gauge_power_convex K ho hc hd hg he hb.le
  have hν := withDensity_absolutelyContinuous μ w
  filter_upwards [angular_inverse_ae μ alex K ho hc hw hm hd hg he hn hf hne,
    homogeneous_pair_ae μ K ho hc hw hm hd hg he,
    transport_pair_regular μ ho hc hw hm (support_convex_univ K),
    hν.ae_le (alex _ _ ho hV), hν.ae_le (ae_diff_convex_interior μ hV)]
    with y hi hp ht hv hdv
  obtain ⟨hr,hρ,hh,hyY,hθY,hr',A,B,H,hA,_,hH,hpos,hab,_,hzero,hB⟩ := hi
  have hy := ht.1
  have hG := ht.2.2.1
  obtain ⟨z,C,hC⟩ := hv hy
  have hv' := gradient_slope ho hV hy (hdv (by rwa [ho.interior_eq]))
  rw [← hC.slope_eq ho hy hv'] at hC
  have hcg := gauge_power_hessian K ho hc hd hg he hb.le hy hρ hG hA hC
  have hg' := gauge_diff_from_power ho hg hy hρ hG
  have hgrad := hp.2.2.2.2.2.2
  let θ := polarUnit (gradient G y)
  let Y := gradient h θ
  let J := (fderiv ℝ Z y).toLinearMap
  have hj : ∀ v, J v = (g y)⁻¹ • (v - (⟪θ,v⟫ / h θ) • Y) :=
    radial_position_derivative hρ hyY hg' hgrad
  have hu := angular_trace_energy A.toLinearMap B.toLinearMap C.toLinearMap H.toLinearMap
    J θ Y hn hh hρ hr hb hθY hr' hj hH.1 hzero hpos hA.1 hab hB
    (by
        intro v
        rw [show ‖gradient G y‖ • θ = gradient G y from polarUnit_recover _]
        exact hcg v)
  obtain ⟨hpc,L,hl,htc,henergy⟩ := hu
  refine ⟨hρ,hh,H,C,L,hH,hC,hpc,hl,htc,?_⟩
  change ⟪gradient g y,L (gradient g y)⟫ = _ ∧ J (L (gradient g y)) = 0
  change gradient g y = (h θ)⁻¹ • θ at hgrad
  rw [hgrad]
  exact henergy

end P21481
