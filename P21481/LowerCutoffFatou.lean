import P21481.AngularRepresentation
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lower_cutoff_fatou {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧ (∀ x, (∀ᶠ i in atTop, x ∈ A i) → g x = f x) ∧
      (∫⁻ x, g x ∂ρ) ≤ liminf (fun i => ∫⁻ x in A i, f x ∂ρ) atTop := by
  let F := fun i => (A i).indicator f
  have hm (i : ℕ) : Measurable (F i) := hf.indicator (ha i)
  refine ⟨fun x => liminf (fun i => F i x) atTop,Measurable.liminf hm,?_,?_⟩
  · intro x hx
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with i hi
    exact (indicator_of_mem hi f).symm
  simpa only [F,lintegral_indicator (ha _)] using (lintegral_liminf_le (μ := ρ) hm)

end P21481
