import P21481.AlexandrovInteriorHalf
import P21481.StrictInteriorTwo
import P21481.InteriorSectionDomain
import P21481.InteriorSectionDensity
import P21481.TiltSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Cut around any prescribed point. The density and both numerical bounds
are unchanged, and the original equation holds on every Borel subset. -/
theorem strict_local_section (hz : z ∈ ball x r)
    (hc : StrictConvexOn ℝ (ball x r) u)
    (hd : ∀ w ∈ ball x r, ContDiffAt ℝ 2 ρ w)
    {a b : ℝ} (hb : ∀ w ∈ ball x r, a ≤ ρ w ∧ ρ w ≤ b)
    (hm : ∀ A ⊆ ball x r, MeasurableSet A →
      μ (slopeImage (ball x r) u A) = ∫⁻ w in A, ENNReal.ofReal (ρ w) ∂μ) :
    ∃ (S : Set E) (p : E) (t s H : ℝ), IsOpen S ∧ 0 < s ∧ ball z s ⊆ S ∧
      closure S ⊆ ball x r ∧ S ⊆ ball z 1 ∧ ZeroBoundaryConvex S (sectionTilt u p t) ∧
      (∀ w ∈ S, a ≤ ρ w ∧ ρ w ≤ b) ∧ 0 < H ∧
      (∀ y ∈ S, ∀ w ∈ S, |ρ y - ρ w| ≤ H * Real.sqrt ‖y-w‖) ∧
      ∀ A ⊆ S, MeasurableSet A →
        μ (slopeImage S (sectionTilt u p t) A) = ∫⁻ w in A, ENNReal.ofReal (ρ w) ∂μ := by
  obtain ⟨R,hR,hsmall,hD⟩ := sectionTilt_radius hz
  obtain ⟨p,t,S,ho,hz',hcl,hzero⟩ := sectionTilt_domain isOpen_ball hc hR hD
  obtain ⟨H,hH,hρ⟩ := sectionTilt_holder hsmall (fun w hw => hd w (hD hw))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz')
  have hS : S ⊆ closedBall z R := subset_closure.trans hcl
  refine ⟨S,p,t,s,H,ho,hs,hsub,hcl.trans hD,
    hS.trans (closedBall_subset_ball (by linarith)),hzero,fun w hw => hb w (hD (hS hw)),
    hH,fun y hy w hw => hρ y (hS hy) w (hS hw),?_⟩
  intro A hA hmeas
  rw [sectionTilt_mass μ,slopeImage_restrict hc.convexOn (hS.trans hD)
    (show A ⊆ interior S by rwa [ho.interior_eq])]
  exact hm A (hA.trans (hS.trans hD)) hmeas

end P21481
