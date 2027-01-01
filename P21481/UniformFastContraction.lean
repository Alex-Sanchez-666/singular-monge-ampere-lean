import P21481.FastSectionExpansion
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem uniform_fast_contraction (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ b > (1:ℝ), ∀ (D : Set E) (u : E → ℝ) (H : ℝ),
      IsOpen D → Bornology.IsBounded D → ConvexOn ℝ D u → ContinuousOn u (closure D) →
      (0:E) ∈ D → u 0 = 0 →
      (∀ x ∈ D, 0 ≤ u x ∧ u x ≤ H) → (∀ z ∈ frontier D, u z = H) →
      (∀ x ∈ D, -x ∈ D ∧ u (-x) = u x) →
      (∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A) →
      ∀ h : ℝ, 0 < h → h ≤ H → ∀ x ∈ closure D, u x ≤ h/2 →
        b • x ∈ D ∧ u (b • x) < h := by
  let a := (1/32:ℝ)^Module.finrank ℝ E
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/a)
  have hpos : 0 < (N:ℝ) := (by positivity : 0 < 2/a).trans hN
  refine ⟨1+1/(2*(N:ℝ)),lt_add_of_pos_right _ (by positivity),?_⟩
  intro D u H ho hb hc hu hz h0 hm hf hsym he h hh hle x hx hv
  have hi : x ∈ D := by
    by_contra hn
    have h' := hf x ⟨hx,fun h => hn (interior_subset h)⟩
    linarith
  exact fast_section_expansion μ ho hb hc hu hz h0 hm hf hsym he
    ((div_lt_iff₀ ha).mp hN) hh hle hi hv

end P21481
