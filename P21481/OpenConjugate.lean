import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


noncomputable def openConjugate (D : Set E) (G : E → ℝ) (x : E) :=
  ⨆ y : D, ⟪(y:E),x⟫ - G y

def FiniteConjugate (D : Set E) (G : E → ℝ) : Prop :=
  ∀ x : E, BddAbove (range fun y : D => ⟪(y:E),x⟫ - G y)

variable {D : Set E} {G : E → ℝ} (hb : FiniteConjugate D G)
include hb

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_conjugate_lower (x : E) {y : E} (hy : y ∈ D) :
    ⟪y,x⟫ - G y ≤ openConjugate D G x :=
  le_ciSup (hb x) (⟨y,hy⟩ : D)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_conjugate_convex (hne : D.Nonempty) : ConvexOn ℝ univ (openConjugate D G) := by
  let : Nonempty D := hne.to_subtype
  refine ⟨convex_univ,?_⟩
  intro x _ z _ a b ha hb' hab
  apply ciSup_le
  intro y
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (open_conjugate_lower hb x y.property) ha,
    mul_le_mul_of_nonneg_left (open_conjugate_lower hb z y.property) hb',
    congrArg (fun t : ℝ => t * G y) hab]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_conjugate_pair {y x : E} (hy : y ∈ D) (hs : x ∈ slopes D G y) :
    openConjugate D G x = ⟪y,x⟫ - G y ∧ y ∈ slopes univ (openConjugate D G) x := by
  let : Nonempty D := ⟨⟨y,hy⟩⟩
  have he : openConjugate D G x = ⟪y,x⟫ - G y := by
    refine le_antisymm ?_ (open_conjugate_lower hb x hy)
    apply ciSup_le
    intro z
    have hh := hs z z.property
    rw [real_inner_comm _ x,inner_sub_left] at hh
    linarith
  refine ⟨he,?_⟩
  intro z _
  rw [he,inner_sub_right]
  linarith [open_conjugate_lower hb z hy]

end P21481
