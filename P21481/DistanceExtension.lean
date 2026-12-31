import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

/-- Infimal convolution with a multiple of distance, localized to A. -/
noncomputable def distanceExtension (A : Set E) (f : E → ℝ) (L : ℝ) (x : E) : ℝ :=
  sInf ((fun y => f y + L * dist x y) '' A)

theorem distanceExtension_attains {A : Set E} (ha : IsCompact A) (hn : A.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f A) (L : ℝ) (x : E) :
    ∃ y ∈ A, distanceExtension A f L x = f y + L * dist x y ∧
      ∀ z ∈ A, distanceExtension A f L x ≤ f z + L * dist x z := by
  let g := fun y => f y + L * dist x y
  have hg : ContinuousOn g A := by unfold g; fun_prop
  obtain ⟨y,hy,hm⟩ := ha.exists_isMinOn hn hg
  have he : distanceExtension A f L x = g y := by
    apply IsLeast.csInf_eq
    exact ⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  exact ⟨y,hy,he,fun z hz => he.le.trans (hm hz)⟩

end P21481
