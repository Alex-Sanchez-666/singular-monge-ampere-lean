import P21481.ContactDimension
import P21481.StrictSlopeOfProjectedMass
import P21481.SingletonPoint
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


theorem plane_coercive [Nontrivial E] (hc : ConvexOn ℝ univ f)
    (hz : f 0 = 0) (hn : ∀ z, 0 ≤ f z) (hp : ∀ x : E, x ≠ 0 → 0 < f x) :
    ∃ r > (0:ℝ), ∀ x : E, r*‖x‖ ≤ f x + r := by
  obtain ⟨w,hw⟩ := exists_ne (0:E)
  have hunit (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn ⟨_,hunit w hw⟩
    ((hc.continuousOn isOpen_univ).mono (subset_univ _))
  have hr := hp v (by intro h; simp [h] at hv)
  refine ⟨f v,hr,?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · linarith [mul_le_mul_of_nonneg_left hx hr.le,hn x]
  have h1 := lt_of_not_ge hx
  have h2 := zero_lt_one.trans h1
  have h3 := hmin (hunit x (norm_pos_iff.mp h2))
  have h4 := hc.2 (mem_univ x) (mem_univ (0:E))
    (inv_nonneg.mpr h2.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)) (by ring)
  rw [smul_zero,add_zero,smul_eq_mul,smul_eq_mul,hz,mul_zero,add_zero] at h4
  have h5 := h3.trans h4
  rw [inv_mul_eq_div,le_div_iff₀ h2] at h5
  linarith

end
end P21481
