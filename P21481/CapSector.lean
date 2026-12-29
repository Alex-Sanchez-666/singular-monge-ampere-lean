import P21481.CapPatch
open scoped Pointwise
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

def rankSector (e : E) (ρ h : ℝ) : Set E :=
  {x | ρ < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x - ‖x‖ • e‖ < h*‖x‖}

theorem rankSector_open (e : E) (ρ h : ℝ) : IsOpen (rankSector e ρ h) := by
  have H : Continuous (fun x : E => ‖x - ‖x‖ • e‖) :=
    (continuous_id.sub (continuous_norm.smul continuous_const)).norm
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt H (continuous_const.mul continuous_norm)))

theorem cap_sector {e : E} (he : ‖e‖ = 1) {r h w : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hw : w ≤ 1) (hw' : 4*w ≤ r*h) (hw'' : 4*w ≤ r)
    (T : E ≃ₗ[ℝ] E) :
    T '' rankCap e r w ⊆ (4:ℝ) • (T '' rankSector e (r/8) h) := by
  rintro _ ⟨x,⟨c,hc,hc',hx⟩,rfl⟩
  have hcn : ‖c • e‖ = c := by
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (hr.trans hc).le]
  have h0 := (abs_norm_sub_norm_le x (c • e)).trans hx
  rw [hcn] at h0
  have hl : r/2 < ‖x‖ := by linarith [(abs_le.mp h0).1]
  have hu : ‖x‖ < 4 := by linarith only [(abs_le.mp h0).2,hw,hc']
  have ht : ‖x - ‖x‖ • e‖ < h*‖x‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (c • e) (‖x‖ • e)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,he,mul_one,abs_sub_comm] at h1
    linarith [mul_lt_mul_of_pos_left hl hh]
  apply mem_smul_set.mpr
  refine ⟨T ((4:ℝ)⁻¹ • x),⟨_,?_,rfl⟩,?_⟩
  · have H : ‖(4:ℝ)⁻¹ • x‖ = (4:ℝ)⁻¹*‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    change r/8 < ‖(4:ℝ)⁻¹ • x‖ ∧ ‖(4:ℝ)⁻¹ • x‖ < 1 ∧ _
    refine ⟨by rw [H]; linarith,by rw [H]; linarith,?_⟩
    rw [H,← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [← map_smul,smul_inv_smul₀ (by norm_num : (4:ℝ) ≠ 0)]
end P21481
