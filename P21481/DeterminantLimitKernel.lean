import P21481.DeterminantLinearization
open Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem determinant_limit_kernel {B H : E →L[ℝ] E} {V : ℕ → E →L[ℝ] E} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ i, 0 < a i)
    (he : ∀ᶠ i in atTop, (V i).det = B.det)
    (ht : Tendsto (fun i => (a i)⁻¹ • (V i - B)) atTop (𝓝 H)) :
    fderiv ℝ (fun T : E →L[ℝ] E => T.det) B H = 0 := by
  let F := fun T : E →L[ℝ] E => T.det
  have hd : ContDiff ℝ 2 F := determinant_smooth.of_le (by simp)
  have hf := (hd.differentiable (by norm_num) B).hasFDerivAt.hasFDerivWithinAt (s := univ)
  have h0 : Tendsto (fun i => V i - B) atTop (𝓝 0) := by
    have h := ha.smul ht
    simp only [zero_smul] at h
    exact h.congr' (Eventually.of_forall fun i => smul_inv_smul₀ (hp i).ne' _)
  have hh := hf.lim (c := fun i => (a i)⁻¹) h0 (Eventually.of_forall fun _ => mem_univ _) ht
  apply tendsto_nhds_unique hh
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  rw [add_sub_cancel,show F (V i) = F B from hi,sub_self,smul_zero]

end P21481
