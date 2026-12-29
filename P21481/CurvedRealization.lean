import P21481.SectionGeometry
import P21481.ConeDensityReduction
import P21481.GaugeBounds
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {d : ℕ} [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- All sufficiently small positive parameters give the realization once
the inverse density satisfies the two-sided estimate for that parameter. -/
theorem curved_section_realization
    (hd : 2*l = d+(a+1)) (hl : a+1 < l) (ha : 0 < a)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hj : Module.finrank ℝ V + 1 < Module.finrank ℝ E)
    (hw : IsOpen W) (hcompact : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hW : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ c M : ℝ, 0 < c → c ≤ M →
    (let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
     let p := inverseDensity μ F (fderiv ℝ F)
     ∀ z ∈ sectionCone e W, c ≤ p z ∧ p z ≤ M) →
    let H := angularPotential e l a (coneFactor a τ k)
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let X := rankSublevel (sectionCone e W) F
    let u := supportConjugate X H
    let p := inverseDensity μ F (fderiv ℝ F)
    RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧
      StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧ (∀ y ∈ X, c ≤ p y ∧ p y ≤ M) ∧
      (0:E) ∈ frontier X ∧ outerNormals X (gradient u 0) = sectionPolar e W ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) =
        Module.finrank ℝ V + 1 ∧
      gradient (dualBall u) '' X = ball (0:E) 1 \ sectionPolar e W := by
  obtain ⟨hs,c,_,hc',_,hbound⟩ := gaugeSq_bounds hc (hw.mem_nhds h0)
    (hcompact.isBounded.subset subset_closure) (curved_of_geometry hw hc h0 hW)
  have hn (z : V) (hz : 0 < gaugeSq W z) : z ≠ 0 := by
    intro h
    simp [gaugeSq,h] at hz
  exact cone_realization_of_density μ hd hl ha he ho hj hw hcompact hc h0
    (gaugeSq_sublevel hw hc h0) ((continuous_gauge hc (hw.mem_nhds h0)).pow 2)
    (fun z hz => hs z (hn z hz)) (gaugeSq_scale W) hc'
    (fun z _ hz v => (hbound z (hn z hz) v).1)
end P21481
