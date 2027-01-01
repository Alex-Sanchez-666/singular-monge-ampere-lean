import P21481.RealJointLocalLimit
import P21481.CylinderPotential
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem isotropic_of_cylinder (V : Submodule ℝ E) (f : E → ℝ)
    {k : ℕ} (hk : 0 < k) {H : E → ℝ} (hc : Continuous H)
    (hl : TendstoLocallyUniformly (cylinderPotential V f k) H atTop) :
    TendstoLocallyUniformly
      (fun R : ℝ => fun x => f (R • x) / R^(1+1/(k:ℝ)))
      (fun x => H (V.starProjection x)) atTop := by
  let p := 1+1/(k:ℝ)
  have hp : 0 < p := by unfold p; positivity
  apply (real_joint_local_limit (hc.comp V.starProjection.continuous)).mpr
  intro x
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 x
  have ht : Tendsto (fun y : ℝ × E => y.1^p) l atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_fst
  have hq : Tendsto (fun y : ℝ × E => y.1^(-(1/(k:ℝ)))) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1/(k:ℝ))).comp tendsto_fst
  let g := fun y : ℝ × E =>
    V.starProjection y.2 + y.1^(-(1/(k:ℝ))) • Vᗮ.starProjection y.2
  have hg : Tendsto g l (𝓝 (V.starProjection x)) := by
    have h : Tendsto (fun y : ℝ × E => y.2) l (𝓝 x) := tendsto_snd
    simpa [g,Function.comp_def] using ((V.starProjection.continuous.tendsto x).comp h).add
      (hq.smul ((Vᗮ.starProjection.continuous.tendsto x).comp h))
  refine (((real_joint_local_limit hc).mp hl _).comp (ht.prodMk hg)).congr' ?_
  filter_upwards [(show Tendsto Prod.fst l atTop from tendsto_fst).eventually
    (eventually_gt_atTop 0)] with y hy
  change 0 < y.1 at hy
  change cylinderPotential V f k (y.1^p)
    ((V.orthogonalProjectionOnto y.2 : E) +
      ((y.1^(-(1/(k:ℝ))) • Vᗮ.orthogonalProjectionOnto y.2 : Vᗮ) : E)) =
    f (y.1 • y.2) / y.1^p
  rw [cylinderPotential_pair,cylinderScale]
  change f ((y.1^p)^((k:ℝ)/(k+1)) • V.starProjection y.2 +
    y.1^p • y.1^(-(1/(k:ℝ))) • Vᗮ.starProjection y.2) / _ = _
  have he : p*((k:ℝ)/(k+1)) = 1 := by unfold p; field_simp
  rw [← Real.rpow_mul hy.le,he,Real.rpow_one,smul_smul,← Real.rpow_add hy,
    show p + -(1/(k:ℝ)) = 1 by unfold p; ring,Real.rpow_one,← smul_add,
    V.starProjection_orthogonal_val,add_comm,sub_add_cancel]

end P21481
