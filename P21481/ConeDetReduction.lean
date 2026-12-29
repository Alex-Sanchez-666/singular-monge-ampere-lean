import P21481.CurvedRealization
import P21481.ScaleDensity
import P21481.ConeRankBounds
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


theorem curved_realization_of_det {n : ℕ}
    (hr : Module.finrank ℝ E = l+n+1) (hl : l = a+n+2) (ha : 0 < a)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hj : Module.finrank ℝ V + 1 < Module.finrank ℝ E)
    (hw : IsOpen W) (hcompact : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hW : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let S := coneScale e l a W
    (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ z ∈ sectionCone e W,
      b*S z^(l+n) ≤ |(fderiv ℝ F z).det| ∧ |(fderiv ℝ F z).det| ≤ B*S z^(l+n)) →
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
    let H := angularPotential e l a (coneFactor a τ k)
    let X := rankSublevel (sectionCone e W) F
    let u := supportConjugate X H
    let p := inverseDensity μ F (fderiv ℝ F)
    RealizedTransport μ X H F p ∧ IsOpen X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧
      StrictConvex ℝ (closure X) ∧ ContDiffOn ℝ ∞ p X ∧ (∀ y ∈ X, c ≤ p y ∧ p y ≤ M) ∧
      (0:E) ∈ frontier X ∧ outerNormals X (gradient u 0) = sectionPolar e W ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) =
        Module.finrank ℝ V + 1 ∧
      gradient (dualBall u) '' X = ball (0:E) 1 \ sectionPolar e W := by
  intro k
  filter_upwards [curved_section_realization μ (d:=l+n+1) (l:=l) (a:=a)
    (by omega) (by omega) ha he ho hj hw hcompact hc h0 hW,self_mem_nhdsWithin] with τ hτ ht
  intro F S hdet
  obtain ⟨b,B,hb,hB,hj'⟩ := hdet
  obtain ⟨u,U,hu,hU,hf⟩ := cone_rank_bounds ha (show a < l by omega) (show 0 < τ from ht)
    he ho hw hcompact hc h0 hW
  obtain ⟨c,M,hc',hm,hp⟩ := inverseDensity_of_scale μ hr hu hU hb hB hf hj'
  exact ⟨c,M,hc',hm,hτ c M hc' hm hp⟩
end P21481
