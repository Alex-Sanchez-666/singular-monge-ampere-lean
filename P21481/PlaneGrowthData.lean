import P21481.PlaneNonradialSplit
import P21481.PlaneTransverseInner
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}


def PlaneTransverse (f : E → ℝ) (V : Submodule ℝ E) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A > (0:ℝ), ∀ x : E, ∀ y ∈ slopes univ f x,
    ∀ w : Vᗮ, ‖w‖ = 1 → |⟪y,(w:E)⟫|^n ≤ A*(1+‖x‖)

omit [FiniteDimensional ℝ E] in
theorem plane_transverse_rescale {V : Submodule ℝ E} {b : ℝ} (hb : 0 < b)
    (h : PlaneTransverse f V) : PlaneTransverse (b • f) V := by
  intro n hn
  obtain ⟨A,hA,ha⟩ := h n hn
  refine ⟨b^n*A,by positivity,?_⟩
  intro x y hy w hw
  have h1 := ha x _ (plane_rescale_slope hb hy) w hw
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hb),mul_pow,inv_pow,
    inv_mul_eq_div,div_le_iff₀ (pow_pos hb n)] at h1
  exact h1.trans_eq (by ring)

def PlaneGrowthData (f : E → ℝ) (V : Submodule ℝ E) : Prop :=
  Module.finrank ℝ V = 1 ∧
  Tendsto (fun R => Real.log (sphereMaximum f R) / Real.log R) atTop (𝓝 2) ∧
  TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x)/sphereMaximum f R)
    (fun x => ‖V.orthogonalProjectionOnto x‖^(2:ℝ)) atTop ∧ PlaneTransverse f V

theorem plane_growth_rescale [Nontrivial E] {V : Submodule ℝ E} {b : ℝ} (hb : 0 < b)
    (hf : Continuous f) (h : PlaneGrowthData f V) : PlaneGrowthData (b • f) V := by
  refine ⟨h.1,?_,rescale_profile hb hf h.2.2.1,plane_transverse_rescale hb h.2.2.2⟩
  refine (rescale_log_limit hb (by norm_num : (0:ℝ) < 2) h.2.1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hr
  rw [rescale_sphere_max hf hb hr]

end
end P21481
