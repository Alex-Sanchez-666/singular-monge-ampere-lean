import P21481.PoleMap
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]

theorem unit_pole_frame (hd : Module.finrank ℝ E = d) {u : E} (hu : ‖u‖ = 1) :
    ∃ v : OrthonormalBasis (Fin d) ℝ E, v 0 = u := by
  let s : Set (Fin d) := {0}
  let f := fun _ : Fin d => u
  have ho : Orthonormal ℝ (s.domRestrict f) := by
    refine ⟨fun _ => hu,?_⟩
    intro i j hij
    exact (hij (Subtype.ext ((show i.val = 0 from i.property).trans
      (show j.val = 0 from j.property).symm))).elim
  obtain ⟨v,hv⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hd : Module.finrank ℝ E = Fintype.card (Fin d)) ho
  exact ⟨v,hv 0 (by simp [s])⟩
end P21481
