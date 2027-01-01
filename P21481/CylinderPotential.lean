import P21481.CylinderScaleMass
import P21481.CylinderTestLimit
import P21481.ProjectedOpenMass
import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


noncomputable def cylinderPotential (V : Submodule ℝ E) (f : E → ℝ) (k : ℕ)
    (t : ℝ) (y : E) : ℝ :=
  cylinderScale V f k t (V.orthogonalProjectionOnto y) (Vᗮ.orthogonalProjectionOnto y)

theorem cylinderPotential_convex (V : Submodule ℝ E) (k : ℕ) {f : E → ℝ}
    (hc : ConvexOn ℝ univ f) {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ univ (cylinderPotential V f k t) := by
  let A : E →L[ℝ] E :=
    t^((k:ℝ)/(k+1)) • V.starProjection + t • Vᗮ.starProjection
  change ConvexOn ℝ univ (fun y => f (A y)/t)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  change f (A (a • x + b • y)) / t ≤ a • (f (A x) / t) + b • (f (A y) / t)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (hc.2 (mem_univ _) (mem_univ _) ha hb he) ht.le

theorem cylinderPotential_pair (V : Submodule ℝ E) (f : E → ℝ) (k : ℕ) (t : ℝ)
    (x : V) (z : Vᗮ) :
    cylinderPotential V f k t ((x:E)+(z:E)) = cylinderScale V f k t x z := by
  have hx : (x:E) ∈ (Vᗮ)ᗮ := by simp
  unfold cylinderPotential
  rw [map_add,map_add,V.orthogonalProjectionOnto_mem_subspace_eq_self,
    V.orthogonalProjectionOnto_apply_of_mem_orthogonal z.property,
    Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,
    Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,zero_add,add_zero]

end P21481
