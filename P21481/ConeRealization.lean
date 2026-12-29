import P21481.ConeShape
import P21481.JacobianSmooth
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}
variable {l a : ℕ} {f : V → ℝ} {D : V → V}

open scoped ContDiff
variable {k : V → ℝ} {τ : ℝ} {d : ℕ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Conditional cone realization, isolating the kernel, power concavity and
density bounds needed from the angular estimates. -/
theorem cone_realization_of_estimates (hd : 2*l = d+(a+1)) (hl : a+1 < l)
    (ha : 0 < a) (ht : 0 < τ) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hk : ContDiffOn ℝ ∞ k W)
    (hp : ∀ w ∈ W, 0 ≤ k w) (hb : ∀ M : ℝ, IsClosed {w ∈ W | k w ≤ M})
    (h1 : ConcaveOn ℝ W (inverseRoot a (coneFactor a τ k)))
    (h2 : ConcaveOn ℝ W (inverseRoot (a+1) (angularSize a (coneFactor a τ k) (coneFactorD a τ k))))
    (hW : Bornology.IsBounded W) (hj : Module.finrank ℝ V + 1 < Module.finrank ℝ E)
    {c M : ℝ} (hc0 : 0 < c) (hcM : c ≤ M)
    (hbnd : let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
            let p := inverseDensity μ F (fderiv ℝ F)
            ∀ z ∈ sectionCone e W, c ≤ p z ∧ p z ≤ M) :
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
  intro H F X u p
  obtain ⟨hs,hsm,hx,hstrict⟩ := cone_shape_reduction hd hl ha ht he ho hw hc h0 hk hp hb h1 h2
  obtain ⟨hF,hbX,hcl⟩ := conePotential_sublevel hd (by omega) ha ht he ho hw hc h0 hk hp hb
  have hl' : 0 < l := by omega
  have hz : H 0 = 0 := by simp [H,angularPotential,rayMono,hl'.ne']
  have hn : ∀ z ∈ sectionCone e W, 0 ≤ H z := fun _ h =>
    (mul_pos (rayMono_pos h.1 _ _) (coneFactor_positive a ht hc h0 hp h.2)).le
  have hdiff : ∀ z ∈ sectionCone e W, DifferentiableAt ℝ H z := fun _ h =>
    (conePotential_calculus l ha τ he ho hw hc h0 hk h).1.differentiableAt
  have hcont : ∀ z ∈ sectionCone e W, ContDiffAt ℝ ∞ F z := fun _ h =>
    hsm.contDiffAt ((sectionCone_open e hw).mem_nhds h)
  have hJ : ∀ z ∈ sectionCone e W, HasStrictFDerivAt F (fderiv ℝ F z) z :=
    fun z h => (hcont z h).hasStrictFDerivAt (by simp)
  obtain ⟨hr,hopen,hrange⟩ := section_transport μ he ho h0 hw hW hj (by omega : 0 < d)
    hF hz hn hdiff hs hJ hbX hx hcl hc0 hcM hbnd
  refine ⟨hr,hopen,hx,hbX,hstrict,?_,fun _ h => hbnd _ h.1,hrange⟩
  intro z h
  have hd0 : (fderiv ℝ F z).det ≠ 0 := by
    intro heq
    have hh : 0 < inverseDensity μ F (fderiv ℝ F) z := hc0.trans_le (hbnd z h.1).1
    simp [inverseDensity,heq] at hh
  have hf0 : F z ≠ 0 := by
    intro heq
    have hne : (0:E) ≠ z := (ray_ne_zero h.1.1).symm
    have hh : H z + ⟪F z,0-z⟫ < H 0 := hs z h.1 0 (mem_insert _ _) hne
    exact (hn z h.1).not_gt (by simpa [heq,hz] using hh)
  exact (inverseDensity_smooth μ (hcont z h.1)
    ((hcont z h.1).fderiv_right (by simp)) hf0 hd0).contDiffWithinAt
end P21481
