import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem angular_unit_ae {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) : ∀ᵐ θ ∂α, ‖θ‖ = 1 := by
  have ho : IsOpen {θ : E | ‖θ‖ ≠ 1} := isOpen_ne_fun continuous_norm continuous_const
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply le_of_not_gt
  intro hp
  obtain ⟨θ,hn,_,he⟩ := (h.2.2.1 _ ho).mp hp
  exact hn he

end P21481
