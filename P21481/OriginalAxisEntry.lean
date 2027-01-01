import P21481.RotatePrincipalLengths
import P21481.RotatingPreimage
import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem original_axis_entry {μ : Measure E}
    {d : ℕ} [NeZero d] (k : Fin d) (u : ℕ → EntirePotential μ)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {X : C(Ioi (0:ℝ),NonemptyCompacts E)}
    (hx : X ∈ lateFamily (fun i => rotatedInputs (u i)) s) (he : longDimension X = k.val)
    {B η : ℝ} (hb : 0 < B) (hη : 0 < η) (N : ℕ) (T : ℝ) :
    ∃ i ≥ N, ∃ t > (0:ℝ), T*s i ≤ t ∧
      ∀ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
        closedBall a 1 ⊆ L ⁻¹' sectionAt univ (u i).f t →
        L ⁻¹' sectionAt univ (u i).f t ⊆ closedBall 0 B → p.l k / p.l 0 ≤ η := by
  obtain ⟨i,hi,f,⟨R,rfl⟩,t,ht,hts,h⟩ := late_axis_entry k hs hx he hb hη N T
  refine ⟨i,hi,t,ht,hts,?_⟩
  intro L p a hin hout
  obtain ⟨r,hr⟩ := rotate_principal_lengths p R.symm
  have hu := h _ r a
  rw [rotating_preimage,hr] at hu
  exact hu hin hout

end P21481
