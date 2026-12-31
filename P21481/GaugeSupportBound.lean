import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gauge_support_bound {K : Set E} {θ z : E} {h : ℝ}
    (hm : ∀ w ∈ K, ⟪θ,w⟫ ≤ h) (hz : ∃ r : ℝ, 0 < r ∧ z ∈ r • K)
    (hh : 0 < h) : h⁻¹ * ⟪θ,z⟫ ≤ gauge K z := by
  unfold gauge
  apply le_csInf hz
  rintro t ⟨ht,htz⟩
  obtain ⟨w,hw,rfl⟩ := htz
  rw [real_inner_smul_right,inv_mul_le_iff₀ hh, mul_comm h]
  exact mul_le_mul_of_nonneg_left (hm w hw) ht.le

theorem gauge_contact_gradient [FiniteDimensional ℝ E]
    {D K : Set E} {θ Y y : E} {h : ℝ} (ho : IsOpen D)
    (hd : ∀ z ∈ D, ∃ r : ℝ, 0 < r ∧ z ∈ r • K)
    (hm : ∀ w ∈ K, ⟪θ,w⟫ ≤ h) (hh : 0 < h)
    (hy : y ∈ D) (he : y = gauge K y • Y) (hc : ⟪θ,Y⟫ = h)
    (hg : DifferentiableAt ℝ (gauge K) y) :
    gradient (gauge K) y = h⁻¹ • θ := by
  apply gradient_eq_slope ho hy hg
  intro z hz
  have h' : ⟪θ,y⟫ = gauge K y * h := by
    calc
      _ = ⟪θ,gauge K y • Y⟫ := congrArg (fun x => ⟪θ,x⟫) he
      _ = _ := by rw [real_inner_smul_right,hc]
  rw [real_inner_smul_left,inner_sub_right,h',mul_sub,mul_comm (gauge K y),
    inv_mul_cancel_left₀ hh.ne']
  linarith [gauge_support_bound hm (hd z hz) hh]

end P21481
