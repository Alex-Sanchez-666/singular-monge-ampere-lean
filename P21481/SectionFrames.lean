import P21481.IterateSplitting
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

variable [NeZero (Module.finrank ℝ E)]

def SectionFrames (f : E → ℝ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) : Prop :=
  ∀ t > (0:ℝ), closedBall (a t) 1 ⊆ L t ⁻¹' sectionAt univ f t ∧
    L t ⁻¹' sectionAt univ f t ⊆ closedBall 0 (2*(Module.finrank ℝ E:ℝ))

def HasAxisSplit (f : E → ℝ) : Prop :=
  ∃ k : Fin (Module.finrank ℝ E), 0 < k.val ∧
    (∃ L a, SectionFrames f L a ∧ ∀ t, Nonempty (PrincipalFrame (L t) (Module.finrank ℝ E))) ∧
    ∀ L a, SectionFrames f L a →
      ∀ p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E), AxisSplitting f L p k

omit [NeZero (Module.finrank ℝ E)] in
theorem section_frames_exist [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] (u : EntirePotential μ)
    {ε : ℝ} (he : ε ≤ 1/2) (hp : u.Pinched ε) :
    ∃ L a, SectionFrames u.f L a ∧ ∀ t, Nonempty (PrincipalFrame (L t) (Module.finrank ℝ E)) := by
  have h (t : ℝ) : ∃ (L : E ≃ₗ[ℝ] E) (a : E), 0 < t →
      closedBall a 1 ⊆ L ⁻¹' sectionAt univ u.f t ∧
      L ⁻¹' sectionAt univ u.f t ⊆ closedBall 0 (2*(Module.finrank ℝ E:ℝ)) := by
    by_cases ht : 0 < t
    · obtain ⟨L,a,hi,ho⟩ := entire_section_john μ ht he u.convex u.nonneg (by
        intro S hs
        rw [← u.mass S hs]
        exact (hp S hs).1)
      exact ⟨L,a,fun _ => ⟨hi,ho⟩⟩
    exact ⟨LinearEquiv.refl ℝ E,0,fun h => (ht h).elim⟩
  choose L a ha using h
  exact ⟨L,a,ha,fun t => principal_frame_exists _ rfl⟩

end P21481
