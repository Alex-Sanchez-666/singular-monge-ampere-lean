import P21481.SoftPositionEnergy
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem soft_position_energy_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hn : 0 < d) (hf : FiniteConjugate D G) (hne : D.Nonempty) {b : ℝ} (hb : 1 < b)
    {η : ℝ} (hη : 0 < η) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let V := fun z => g z ^ b
    let Z := fun z => (g z + η)⁻¹ • z
    ∀ᵐ y ∂μ.withDensity w,
      let θ := polarUnit (gradient G y)
      let ρ := g y
      let J := (fderiv ℝ Z y).toLinearMap
      0 < ρ ∧ 0 < h θ ∧
      ∃ (H C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion h θ (gradient h θ) H ∧
        SecondExpansion V y (gradient V y) C ∧
        (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧ (∀ v, L (C v) = v) ∧
        LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) =
          (ρ / (ρ + η))^2 * (h θ / (b * ρ^b) * LinearMap.trace ℝ E H.toLinearMap) +
          softRadialError b η ρ * ‖ρ⁻¹ • y‖^2 := by
  intro h g V Z
  filter_upwards [angular_trace_ae μ alex K ho hc hw hm hd hg he hn hf hne hb,
    transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y ha ht
  obtain ⟨hρ,hh,H,C,L,hH,hC,hpos,hi,htr,hr,hj⟩ := ha
  have hgy := gauge_diff_from_power ho hg ht.1 hρ ht.2.2.1
  refine ⟨hρ,hh,H,C,L,hH,hC,hpos,hi,?_⟩
  have hu := soft_position_energy hρ hgy hη C.toLinearMap L hC.1 hi hr hj
  rw [htr] at hu
  exact hu

end P21481
