import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem linear_error_zero (L : E →L[ℝ] E)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 (0:E), ‖L v‖ ≤ ε * ‖v‖) :
    ∀ v, L v = 0 := by
  intro v
  by_contra hn
  have hv : v ≠ 0 := by intro he; simp [he] at hn
  have hp := norm_pos_iff.mpr hv
  have hl := norm_pos_iff.mpr hn
  let ε := ‖L v‖ / (2 * ‖v‖)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht0,he⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (h ε (by unfold ε; positivity)))).exists
  have ht' := mem_Ioi.mp ht0
  change ‖L (t • v)‖ ≤ ε * ‖t • v‖ at he
  rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht'.le,← mul_assoc,mul_comm ε,
    mul_assoc] at he
  have hu := le_of_mul_le_mul_left he ht'
  have hh : ε * ‖v‖ = ‖L v‖ / 2 := by unfold ε; field_simp
  linarith

end P21481
