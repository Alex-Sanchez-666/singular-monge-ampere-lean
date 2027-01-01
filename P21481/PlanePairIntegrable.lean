import P21481.PlaneBlockGrowth
import P21481.PlaneShellKernel
import P21481.PlaneShellSummation
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_pair_integrable (h : PlaneCoordinates U X Y T)
    {c P C : ℝ} (hc : 0 < c) (hp : 1 < P) (hC : 1 ≤ C)
    (hn : ∀ t : ℝ, 1 ≤ t → ∀ q : ℝ, |q| ≤ 2*t^4 → |T q 0| ≤ C*t^6)
    (hm : ∀ t : ℝ, 1 ≤ t → ∀ q u : ℝ, |q| ≤ 2*t^4 → |u| ≤ (t^4)^2 → |Y (T q u,u)| ≤ C*t^2) :
    Integrable (Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T)))
      ((volume.restrict (Ioi 0)).prod volume) := by
  let S := Function.uncurry (planeSource c P (planeAverage (planeLegendre U T)) (planeQ T))
  let D := planeTailConstant c P
  have hd : 0 ≤ D := by unfold D planeTailConstant; positivity
  have hi (t : ℝ) (ht : 1 ≤ t) : IntegrableOn S (planeBlock (t^4)) (volume.prod volume) := by
    have ht0 := zero_lt_one.trans_le ht
    have hs := plane_source_near h hc hp (pow_pos ht0 4)
    rw [Measure.prod_restrict] at hs
    exact hs
  apply plane_shell_summation (D:=D*44*C) hi
  intro t ht
  have ht0 := zero_lt_one.trans_le ht
  have hh := plane_shell_subset t
  have hmeas : MeasurableSet (planeShell t) := by
    have hr : Measurable planeRadius := by unfold planeRadius; fun_prop
    have hm : Measurable (fun z => 16*planeRadius z) := measurable_const.mul hr
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const hm).inter (measurableSet_le hr measurable_const))
  have hf : IntegrableOn (fun z => ‖planeNearFlux T z.1 z.2‖) (planeBlock (t^4)) (volume.prod volume) := by
    have hs := (plane_near_strip h (pow_pos ht0 4)).norm
    rw [Measure.prod_restrict] at hs
    exact hs
  have h1 := setIntegral_mono_set hf (Eventually.of_forall fun z => norm_nonneg _)
    (Eventually.of_forall fun z => show z ∈ planeShell t → z ∈ planeBlock (t^4) from fun hz => hh hz)
  have h2 := h1.trans (plane_block_growth h ht hC (hn t ht) (hm t ht))
  refine (setIntegral_mono_on ((hi t ht).mono_set hh).norm
    ((hf.mono_set hh).const_mul (D/t^12)) hmeas ?_).trans ?_
  swap
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D/t^12)).trans_eq ?_
    field_simp
  intro z hz
  change ‖planeSource c P (planeAverage (planeLegendre U T)) (planeQ T) z.1 z.2‖ ≤ _
  rw [plane_transformed_source h hz.1 z.2,norm_mul,Real.norm_eq_abs (deriv _ _)]
  exact mul_le_mul_of_nonneg_right (plane_shell_kernel hc hp ht0 hz) (norm_nonneg _)

end
end P21481
