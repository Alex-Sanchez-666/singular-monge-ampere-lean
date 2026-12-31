import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convex_descend {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : E →ₗ[ℝ] V) {D : Set E} {f : E → ℝ} (hc : ConvexOn ℝ D f)
    (hf : ∀ x ∈ D, ∀ y ∈ D, P x = P y → f x = f y) :
    ∃ G : V → ℝ, ConvexOn ℝ (P '' D) G ∧ ∀ x ∈ D, f x = G (P x) := by
  classical
  let G : V → ℝ := fun z => if h : z ∈ P '' D then f (Classical.choose h) else 0
  have he (x : E) (hx : x ∈ D) : f x = G (P x) := by
    have h : P x ∈ P '' D := ⟨x,hx,rfl⟩
    unfold G
    rw [dite_eq_left h]
    exact hf x hx _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.symm
  refine ⟨G,⟨hc.1.linear_image P,?_⟩,he⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  rw [← map_smul,← map_smul,← map_add,← he _ (hc.1 hx hy ha hb hab),← he x hx,← he y hy]
  exact hc.2 hx hy ha hb hab

end P21481
