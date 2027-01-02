import P21481.ExpansionProof
import P21481.AxisSplitting
import P21481.LeastDimension

section
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem axis_splitting_expanded
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) {ξ : ℝ} (hx : 0 < ξ) :
    ∃ e > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
      (∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ u.f t) ≤
        B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) → HasAxisSplit u.f := by
  exact axis_splitting (fun _ _ => alexandrov_expansion_proved Measure.addHaar) bl bm' bm hd hx

end P21481
end

section
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem least_dimension_expanded {μ : Measure E} [μ.IsAddHaarMeasure]
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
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
          let k := (Module.finrank ℝ W : ℝ)
          longDimension X = Module.finrank ℝ W ∧
          (∀ v, (X v : Set E) = W.subtype '' closedBall 0 ((1/2)*v.val^(k+1)⁻¹)) ∧
          ∀ v > 0, μ.real (B v : Set E) / μ.real (B 1 : Set E) = v^(k/(k+1)) := by
  exact least_dimension (fun _ _ => alexandrov_expansion_proved Measure.addHaar) bl bm' u he ht bm hd hp hx hl

end P21481
end
