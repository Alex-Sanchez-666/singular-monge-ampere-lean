import P21481.ConeWall
import P21481.RadialOpen
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem strict_section_closure {D : Set E} {u : E → ℝ} {h H : ℝ}
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure D))
    (hz : (0:E) ∈ D) (h0 : u 0 = 0) (hh : 0 < h)
    (hm : ∀ x ∈ D, u x ≤ H) (hf : ∀ z ∈ frontier D, u z = H) :
    closure {x ∈ D | u x < h} = {x ∈ closure D | u x ≤ h} := by
  let S := {x ∈ D | u x < h}
  have hi (x : E) (hx : x ∈ D) (hle : u x ≤ h) : x ∈ closure S := by
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
      have ht' : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using ht'.smul (tendsto_const_nhds (x:=x))
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    have hp := sub_nonneg.mpr ht.2.le
    have he : t + (1-t) = 1 := by ring
    have h1 := hc.1 hx hz ht.1.le hp he
    have h2 := hc.2 hx hz ht.1.le hp he
    rw [smul_zero,add_zero] at h1 h2
    rw [h0,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at h2
    exact ⟨h1,h2.trans_lt ((mul_le_mul_of_nonneg_left hle ht.1.le).trans_lt
      (mul_lt_of_lt_one_left hh ht.2))⟩
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨subset_closure hx.1,hx.2.le⟩)
      (isClosed_closure.isClosed_le hu continuousOn_const)
  rintro x ⟨hx,hx'⟩
  by_cases h : x ∈ D
  · exact hi x h hx'
  rw [hf x ⟨hx,fun h1 => h (interior_subset h1)⟩] at hx'
  exact closure_minimal (show D ⊆ closure S from fun y hy => hi y hy ((hm y hy).trans hx'))
    isClosed_closure hx

end P21481
