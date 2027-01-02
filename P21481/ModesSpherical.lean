import P21481.SphericalSeparationProof
import P21481.ModesGlobal
import P21481.ModesLemma
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem modes_global_spherical (hd : 1 < Module.finrank ℝ E)
    {Z : E → ℝ}
    (hs : RadialLinearSolution Z) {C : ℝ}
    (hz : ∀ x : E, |Z x| ≤ C*‖x‖^(1+(Module.finrank ℝ E:ℝ)⁻¹)) :
    Z = 0 := by
  exact modes_global hd spherical_harmonic_separation_proved hs hz

theorem modes_lemma_spherical (hd : 1 < Module.finrank ℝ E)
    {Z : E → ℝ}
    (hs : RadialLinearSolution Z) {C : ℝ}
    (hz : ∀ x ≠ (0:E), |Z x| ≤ C*‖x‖^(1+(Module.finrank ℝ E:ℝ)⁻¹)) :
    ∀ x ≠ (0:E), Z x = 0 := by
  exact modes_lemma hd spherical_harmonic_separation_proved hs hz

end P21481
