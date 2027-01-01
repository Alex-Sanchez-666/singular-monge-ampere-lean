import P21481.RescaleAxes
import P21481.RescaleSphereMax
import P21481.RescaleSlopeCylinder
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E]

theorem rescale_profile {b : ℝ} (hb : 0 < b) {f g : E → ℝ} (hf : Continuous f)
    (h : TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x)/sphereMaximum f R) g atTop) :
    TendstoLocallyUniformly (fun R : ℝ => fun x => (b • f) (R • x)/sphereMaximum (b • f) R) g atTop := by
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro δ hδ x
  obtain ⟨s,hs,ht⟩ := h δ hδ x
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht] with R hr hR
  intro y hy
  rw [rescale_sphere_max hf hb hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hb.ne']
  exact hR y hy

theorem rescale_fast_alternative [NeZero (Module.finrank ℝ E)] {b ε : ℝ} (hb : 0 < b)
    {f : E → ℝ} (hf : Continuous f) (h : FastAlternative f ε) : FastAlternative (b • f) ε := by
  obtain ⟨k,hk,V,hv,ht,hl,hj,hp⟩ := h
  refine ⟨k,hk,V,hv,rescale_axes hb k.val V ht,?_,?_,fun h0 => rescale_profile hb hf (hp h0)⟩
  · refine (rescale_log_limit hb (by positivity : 0 < 1+1/(k.val:ℝ)) hl).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hr
    rw [rescale_sphere_max hf hb hr]
  intro h2
  obtain ⟨⟨a,ha,c,hc,hbounds⟩,J,hJ,hconv,hi,he⟩ := hj h2
  refine ⟨⟨b*a,mul_pos hb ha,b*c,mul_pos hb hc,?_⟩,rescale_slope_cylinder V f hb hJ hconv hi he⟩
  filter_upwards [eventually_gt_atTop 0,hbounds] with R hr hR
  rw [rescale_sphere_max hf hb hr,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hR.1 hb.le,mul_le_mul_of_nonneg_left hR.2 hb.le⟩

end P21481
