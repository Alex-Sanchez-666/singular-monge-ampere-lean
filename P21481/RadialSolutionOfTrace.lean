import P21481.PolarLaplacian
import P21481.RadialDerivativeFamilies
import P21481.ModesLemma
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 650000 in
theorem radial_solution_of_trace {Z : E → ℝ} (hz : ∀ x ≠ 0, ContDiffAt ℝ 2 Z x)
    (he : ∀ r > (0:ℝ), ∀ θ : E, ‖θ‖ = 1 →
      (∑ i, lineSecond Z (r • θ) (stdOrthonormalBasis ℝ E i)) +
        ((Module.finrank ℝ E:ℝ)-1)*lineSecond Z (r • θ) θ = 0) :
    RadialLinearSolution Z := by
  obtain ⟨F,G,H,cg,ch,hf,hg,hh⟩ := radial_derivative_families hz
  let d := (Module.finrank ℝ E:ℝ)
  let V := fun r : ℝ => -((d*r^2) • H r + ((d-1)*r) • G r)
  have hv (r : ℝ) (θ : sphere (0:E) 1) :
      V r θ = -(d*r^2*H r θ + (d-1)*r*G r θ) := rfl
  have hc (r : ℝ) (hr : 0 < r) (θ : sphere (0:E) 1) : ContDiffAt ℝ 2 Z (r • (θ:E)) :=
    hz _ (smul_ne_zero hr.ne' (norm_pos_iff.mp (by simp)))
  have hp (r : ℝ) (θ : sphere (0:E) 1) :
      HasDerivAt (fun t : ℝ => t • (θ:E)) (θ:E) r := by
    simpa using (hasDerivAt_id' r).smul_const (θ:E)
  refine ⟨F,G,H,V,hf,cg,ch,?_,?_,?_,?_⟩
  · intro r hr θ
    rw [hg r hr]
    apply (((hc r hr θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hp r θ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact hf t ht θ
  · intro r hr θ
    rw [hh r hr]
    have ht := (((hc r hr θ).fderiv_right (m:=1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
    have hj := (ht.comp_hasDerivAt r (hp r θ)).clm_apply (hasDerivAt_const r (θ:E))
    simp only [map_zero,add_zero] at hj
    apply hj.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t hu
    exact hg t hu θ
  · intro r hr
    let y := fun z : E => r • (‖z‖⁻¹ • z)
    refine ⟨Z ∘ y,?_,?_,?_⟩
    · intro z h
      have hn : z ≠ 0 := h
      have hy : ContDiffAt ℝ 2 y z :=
        contDiffAt_const.smul (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)
      exact ((hz (y z) (smul_ne_zero hr.ne' (smul_ne_zero (by positivity) hn))).comp z hy).contDiffWithinAt
    · intro θ t ht
      rw [hf r hr,Function.comp_apply]
      simp [y,norm_smul,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']
    intro θ
    rw [hv,hg r hr,hh r hr]
    have hn : ‖(θ:E)‖ = 1 := by simp
    exact (eq_neg_of_add_eq_zero_right (polar_linear_equation hn r (hc r hr θ) (he r hr _ hn))).symm
  intro r _ θ
  rw [hv]
  exact add_neg_cancel _

end P21481
