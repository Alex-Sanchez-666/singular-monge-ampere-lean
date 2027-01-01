import P21481.RotatedInputs
import P21481.LateFamilyOfLoss
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem rotated_late_rank_drop {μ : Measure E} [μ.IsAddHaarMeasure]
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : ∀ i, ε i ≤ 1/2)
    (hp : ∀ i, (u i).Pinched (ε i)) {ξ : ℝ} (hx : 0 < ξ)
    (hl : ∀ i, ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ (u i).f t) ≤
      B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    let U := fun i => rotatedInputs (u i)
    ∃ s : ℕ → ℝ, (∀ i, 0 < s i) ∧ (lateFamily U s).Nonempty ∧
      (∀ C ∈ lateFamily U s, longDimension C < Module.finrank ℝ E) ∧
      ∃ A ∈ lateFamily U s, 0 < longDimension A ∧
        ∀ B ∈ lateFamily U s, longDimension A ≤ longDimension B := by
  intro U
  have h (i : ℕ) := (hp i).mono (he i)
  exact late_family_of_loss u h hx hl U (fun _ => ⟨LinearIsometryEquiv.refl ℝ E,rfl⟩)
    (fun i _ hf => rotated_input_data _ (h i) hf)

end P21481
