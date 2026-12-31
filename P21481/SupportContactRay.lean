import P21481.InverseHessiansAE
import P21481.SingularPolar
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory TopologicalSpace
open scoped ENNReal

theorem support_contact_ray (K : NonemptyCompacts E) (x : E) :
    ∃ p ∈ (K:Set E), ⟪x,p⟫ = bodyGain K x 0 ∧
      ∀ t : ℝ, 0 < t → p ∈ slopes univ (fun z => bodyGain K z 0) (t • x) := by
  obtain ⟨p,hp,he⟩ := (bodyGain_greatest K x 0).1
  dsimp only at he
  rw [sub_zero,real_inner_comm] at he
  refine ⟨p,hp,he,fun t ht => ?_⟩
  refine (bodyGain_of_contact K (θ := t • x) hp ?_).2
  intro z hz
  have h : ⟪z,x⟫ ≤ bodyGain K x 0 := by
    simpa using (bodyGain_greatest K x 0).2 ⟨z,hz,rfl⟩
  rw [real_inner_smul_left,real_inner_smul_left,he,real_inner_comm z x]
  exact mul_le_mul_of_nonneg_left h ht.le

end P21481
