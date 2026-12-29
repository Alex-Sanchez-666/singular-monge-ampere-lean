import P21481.ConeRealization
import P21481.ConeKernelData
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
theorem cone_realization_of_density {q : V → ℝ} {c₀ : ℝ}
    (hd : 2*l = d+(a+1)) (hl : a+1 < l) (ha : 0 < a)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hj : Module.finrank ℝ V + 1 < Module.finrank ℝ E)
    (hw : IsOpen W) (hcompact : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hW : ∀ z, z ∈ W ↔ q z < 1) (hcont : Continuous q)
    (hs : ∀ z, 0 < q z → ContDiffAt ℝ ∞ q z)
    (hr : ∀ z, ∀ r : ℝ, 0 < r → q (r • z) = r^2*q z)
    (hc' : 0 < c₀) (hq2 : ∀ w ∈ W, 0 < q w → ∀ v, c₀*‖v‖^2 ≤ lineSecond q w v) :
    let k := coneKernel (l:ℝ)⁻¹ q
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
  intro k
  obtain ⟨hk,hp,hb,ht⟩ := cone_kernel_data (l:=l) ha (by omega) hw hcompact hc h0
    hW hcont hs hr hc' hq2
  filter_upwards [self_mem_nhdsWithin,ht] with τ hτ hh
  intro c M h1 h2 hbnd
  exact cone_realization_of_estimates μ hd hl ha hτ he ho hw hc h0 hk hp hb hh.1 hh.2
    (hcompact.isBounded.subset subset_closure) hj h1 h2 hbnd
end P21481
