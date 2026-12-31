import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem soft_position_locally_lipschitz {g : E → ℝ} {D : Set E}
    (hg : LocallyLipschitzOn D g) (hp : ∀ x ∈ D, 0 ≤ g x)
    {η R : ℝ} (hη : 0 < η) (hr : 0 ≤ R)
    (hb : ∀ x ∈ D, ‖(g x + η)⁻¹ • x‖ ≤ R) :
    LocallyLipschitzOn D (fun x => (g x + η)⁻¹ • x) := by
  intro x hx
  obtain ⟨L,s,hs,hl⟩ := hg hx
  refine ⟨⟨(1+(L:ℝ)*R)/η,by positivity⟩,s ∩ D,inter_mem hs self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  let Z := fun w => (g w + η)⁻¹ • w
  have he (w : E) (hw : w ∈ D) : (g w + η) • Z w = w :=
    smul_inv_smul₀ (add_pos_of_nonneg_of_pos (hp w hw) hη).ne' _
  have ht : (g y + η) • (Z y - Z z) = y - z + (g z - g y) • Z z := by
    rw [smul_sub,he y hy.2,show g z - g y = (g z + η) - (g y + η) by ring,
      sub_smul,he z hz.2]
    abel
  have hu := norm_add_le (y-z) ((g z - g y) • Z z)
  rw [← ht,norm_smul,Real.norm_of_nonneg (add_nonneg (hp y hy.2) hη.le),norm_smul] at hu
  have hv := hl.dist_le_mul z hz.1 y hy.1
  rw [dist_comm z y,dist_eq_norm,dist_eq_norm] at hv
  have hw := mul_le_mul hv (hb z hz.2) (norm_nonneg _) (by positivity)
  change dist (Z y) (Z z) ≤ (1+(L:ℝ)*R)/η * dist y z
  rw [dist_eq_norm,dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ hη]
  change ‖g z - g y‖ * ‖Z z‖ ≤ _ at hw
  linarith only [hu,hw,mul_nonneg (hp y hy.2) (norm_nonneg (Z y - Z z))]

end P21481
