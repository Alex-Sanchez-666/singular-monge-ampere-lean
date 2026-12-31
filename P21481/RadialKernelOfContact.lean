import P21481.InverseHessiansAE
import P21481.SingularPolar
import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
open scoped ENNReal

theorem radial_kernel_of_contact {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (h : SecondExpansion f x p A)
    (hp : ∀ t : ℝ, 0 < t → p ∈ slopes univ f (t • x)) : A x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hn
  let ε := ‖A x‖ / (2 * ‖x‖)
  have he : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht0,hu⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (h.slopes isOpen_univ (mem_univ x) ε he))).exists
  have ht' := mem_Ioi.mp ht0
  have hq : p ∈ slopes univ f (x + t • x) := by
    simpa only [add_smul,one_smul] using hp (1+t) (by positivity)
  have hl := hu p hq
  rw [sub_self,zero_sub,norm_neg,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht'.le,
    ← mul_assoc,mul_comm ε,mul_assoc] at hl
  have hm := le_of_mul_le_mul_left hl ht'
  have hh : ε * ‖x‖ = ‖A x‖ / 2 := by unfold ε; field_simp
  linarith [norm_pos_iff.mpr hn]

end P21481
