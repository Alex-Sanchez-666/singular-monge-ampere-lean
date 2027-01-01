import P21481.SphereMaximumLimit
import P21481.RealJointLocalLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem normalize_sphere_profile (V : Submodule ℝ E) (hv : 0 < Module.finrank ℝ V)
    {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {f : E → ℝ} (hf : Continuous f)
    (hl : TendstoLocallyUniformly
      (fun R : ℝ => fun x => f (R • x)/R^p)
      (fun x => c * ‖V.orthogonalProjectionOnto x‖^p) atTop) :
    Tendsto (fun R : ℝ => sphereMaximum f R / R^p) atTop (𝓝 c) ∧
    TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x) / sphereMaximum f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^p) atTop := by
  let : Nontrivial V := Module.finrank_pos_iff.mp hv
  obtain ⟨e,he⟩ : ∃ e : V, ‖e‖ = 1 := exists_norm_eq V zero_le_one
  have hm : IsGreatest ((fun x => c * ‖V.orthogonalProjectionOnto x‖^p) ''
      sphere (0:E) 1) c := by
    constructor
    · refine ⟨e,mem_sphere_zero_iff_norm.mpr he,?_⟩
      change c * ‖V.orthogonalProjectionOnto (e:E)‖^p = c
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,he,Real.one_rpow,mul_one]
    rintro _ ⟨x,hx,rfl⟩
    apply mul_le_of_le_one_right hc.le
    exact Real.rpow_le_one (norm_nonneg _) ((V.norm_orthogonalProjectionOnto_apply_le x).trans_eq
      (mem_sphere_zero_iff_norm.mp hx)) hp.le
  have ht := sphere_maximum_limit hf hl hm
  refine ⟨ht,?_⟩
  have hcont : Continuous (fun x => ‖V.orthogonalProjectionOnto x‖^p) :=
    V.orthogonalProjectionOnto.continuous.norm.rpow_const (fun _ => Or.inr hp.le)
  apply (real_joint_local_limit hcont).mpr
  intro x
  have hh := (real_joint_local_limit (continuous_const.mul hcont)).mp hl x
  have hd := hh.div (ht.comp tendsto_fst) hc.ne'
  simp only [Pi.mul_apply] at hd
  rw [mul_div_cancel_left₀ _ hc.ne'] at hd
  refine hd.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with y hy
  have hR : 0 < y.1^p := Real.rpow_pos_of_pos hy _
  change f (y.1 • y.2)/y.1^p / (sphereMaximum f y.1/y.1^p) = _
  rw [div_div_div_cancel_right₀ hR.ne']

end P21481
