import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

noncomputable def sectionAngle (V : Submodule ℝ E) (e y : E) : V :=
  ⟪e,y⟫⁻¹ • V.orthogonalProjectionOnto y

def sectionCone (e : E) (W : Set V) : Set E :=
  {y | 0 < ⟪e,y⟫ ∧ sectionAngle V e y ∈ W}

omit [FiniteDimensional ℝ E] in
def sectionPolar (e : E) (W : Set V) : Set E :=
  {x | ∃ t : ℝ, ∃ ξ : V, x = t • e + (ξ:E) ∧ ∀ w ∈ W, t + ⟪ξ,w⟫ ≤ 0}

theorem sectionAngle_smul (V : Submodule ℝ E) (e y : E) {r : ℝ} (hr : 0 < r) :
    sectionAngle V e (r • y) = sectionAngle V e y := by
  rw [sectionAngle,sectionAngle,real_inner_smul_right,map_smul,mul_inv_rev,← smul_smul,
    inv_smul_smul₀ hr.ne']

theorem sectionCone_smul (hy : y ∈ sectionCone e W) {r : ℝ} (hr : 0 < r) :
    r • y ∈ sectionCone e W := by
  refine ⟨by rw [real_inner_smul_right]; exact mul_pos hr hy.1,?_⟩
  rw [sectionAngle_smul V e y hr]
  exact hy.2

theorem sectionCone_vector (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) {w : V} (hw : w ∈ W) :
    e + (w:E) ∈ sectionCone e W := by
  have hb : ⟪e,e+(w:E)⟫ = 1 := by
    rw [inner_add_right,real_inner_self_eq_norm_sq,he,
      Submodule.inner_left_of_mem_orthogonal w.property ho]
    norm_num
  refine ⟨by rw [hb]; exact one_pos,?_⟩
  rw [sectionAngle,hb,map_add,V.orthogonalProjectionOnto_apply_of_mem_orthogonal ho,
    V.orthogonalProjectionOnto_mem_subspace_eq_self,zero_add,inv_one,one_smul]
  exact hw
end P21481
