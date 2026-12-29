import P21481.ConeJacobianBounds
import P21481.ConeDetReduction
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The prescribed normal cone theorem, with j = dim V + 1. -/
theorem cone_shape (hj : 2 ≤ Module.finrank ℝ V + 1)
    (hd : 2*(Module.finrank ℝ V + 1) < Module.finrank ℝ E - 1)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hb : Bornology.IsBounded W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    ∃ (X : Set E) (H : E → ℝ) (F : E → E) (p : E → ℝ) (c M : ℝ), 0 < c ∧ c ≤ M ∧
    let u := supportConjugate X H
    RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧
      StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧ (∀ y ∈ X, c ≤ p y ∧ p y ≤ M) ∧
      (0:E) ∈ frontier X ∧ outerNormals X (gradient u 0) = sectionPolar e W ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) =
        Module.finrank ℝ V + 1 ∧
      gradient (dualBall u) '' X = ball (0:E) 1 \ sectionPolar e W := by
  let n := Module.finrank ℝ V
  let l := Module.finrank ℝ E - (n+1)
  let a := l-n-2
  have hr : Module.finrank ℝ E = l+n+1 := by unfold l n; omega
  have ha : 0 < a := by unfold a l n; omega
  have hl : l = a+n+2 := by unfold a l n; omega
  have hk : IsCompact (closure W) := hb.isCompact_closure
  have hdim : Module.finrank ℝ V + 1 < Module.finrank ℝ E := by omega
  have H := curved_realization_of_det μ hr hl ha he ho hdim hw hk hc h0 hgeom
  have D := cone_jacobian_bounds hr (show Module.finrank ℝ V = n from rfl) hl ha he ho hw hk hc h0 hgeom
  obtain ⟨τ,hτ,dτ⟩ := (H.and D).exists
  obtain ⟨c,M,hc',hm,h⟩ := hτ dτ
  let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
  let f := coneFactor a τ k
  let F := angularRank e l a f (coneFactorD a τ k)
  exact ⟨rankSublevel (sectionCone e W) F, angularPotential e l a f, F,
    inverseDensity μ F (fderiv ℝ F),c,M,hc',hm,h⟩
end P21481
