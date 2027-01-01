import P21481.PlaneEnvelope
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_legendre_iSup (h : PlaneCoordinates U X Y T) (p y : ℝ) :
    planeLegendre U T p y = ⨆ x : ℝ, p*x - U (x,y) := by
  symm
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro x
    exact (plane_legendre_sup h p y).2 ⟨x,rfl⟩
  exact fun _ hl => ⟨T p y,hl⟩

end
end P21481
