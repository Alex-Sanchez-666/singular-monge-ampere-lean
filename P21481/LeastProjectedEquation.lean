import P21481.FullProjectedMember
import P21481.LateProjectedMember
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem least_projected_equation {μ : Measure E} [μ.IsAddHaarMeasure]
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (ht : Tendsto ε atTop (𝓝 0))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (hp : ∀ i, (u i).Pinched (ε i)) {ξ : ℝ} (hx : 0 < ξ)
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    let U := fun i => rotatedInputs (u i)
    ∃ s : ℕ → ℝ, (∀ i, 0 < s i) ∧ (lateFamily U s).Nonempty ∧
      (∀ C ∈ lateFamily U s, longDimension C < Module.finrank ℝ E) ∧
      (∀ Y ∈ lateFamily U s, ∃ B W, ProjectedMember μ Y B W) ∧
      (∃ X ∈ lateFamily U s, 0 < longDimension X ∧
        ∀ Y ∈ lateFamily U s, longDimension X ≤ longDimension Y) ∧
      ∀ X ∈ lateFamily U s, (∀ Y ∈ lateFamily U s, longDimension X ≤ longDimension Y) →
        ∀ B W, ProjectedMember μ X B W →
          longDimension X = Module.finrank ℝ W ∧
          ∃ (G : W → ℝ) (c d : ℝ≥0∞),
            let ν := (Measure.addHaar : Measure W)
            let F := openConjugate univ G
            let K := fun v : ℝ => {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ (univ : Set W) ∧ G p.1 ≤ p.2}}
            ConvexOn ℝ univ G ∧ (∀ v, (X v : Set E) = W.subtype '' K v.val) ∧
            (∀ v > 0, μ (B v : Set E) = c * ν (K v)) ∧
            0 < c ∧ c ≠ ∞ ∧ 0 < d ∧ d ≠ ∞ ∧
            FiniteConjugate univ G ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ slopes univ F 0 = {0} ∧
            ∀ S, MeasurableSet S → c * ν (slopeImage univ F S) =
              d * singularRadialMeasure ν S := by
  intro U
  obtain ⟨s,hs,hn,hlow,X,hX,hpos,hmin⟩ := rotated_late_rank_drop u he hp hx hl
  have hdata (Y) (hy : Y ∈ lateFamily U s) :=
    late_projected_member bm hd u he ht hp hy (hlow Y hy)
  have hdom (Y) (hy : Y ∈ lateFamily U s) : LongDomain (longDimension Y) (sectionDomain Y) := by
    obtain ⟨_,_,h⟩ := hdata Y hy
    exact h.domain (hpos.trans_le (hmin Y hy)) (hlow Y hy)
  refine ⟨s,hs,hn,hlow,hdata,⟨X,hX,hpos,hmin⟩,?_⟩
  intro Y hy hm B W h
  exact h.full hy hm (hlow Y hy) hdom

end P21481
