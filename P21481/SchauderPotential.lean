import P21481.SchauderFrozenAverage
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def schPrimitive (s : ℝ) : ℝ := ∫ t in (1:ℝ)..s, schCut t

theorem schPrimitive_deriv (s : ℝ) : HasDerivAt schPrimitive (schCut s) s :=
  intervalIntegral.integral_hasDerivAt_right (schCut.continuous.intervalIntegrable 1 s)
    schCut.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter schCut.continuous.continuousAt

theorem schPrimitive_smooth : ContDiff ℝ ∞ schPrimitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (schPrimitive_deriv s).differentiableAt,?_⟩
  rw [show deriv schPrimitive = schCut from funext fun s => (schPrimitive_deriv s).deriv]
  exact schCut.contDiff

noncomputable def schPotential (c : ℝ) (B : E →L[ℝ] E) (v : E) :=
  schPrimitive (schQuad c B v)

theorem schPotential_zero {c : ℝ} {B : E →L[ℝ] E}
    (hl : ∀ v, ‖v‖ ^ 2 ≤ schQuad c B v) (v : E) (hv : 1 ≤ ‖v‖) :
    schPotential c B v = 0 := by
  have h : 1 ≤ schQuad c B v := (show 1 ≤ ‖v‖ ^ 2 by nlinarith).trans (hl v)
  have he : schPotential c B v = ∫ _ in (1:ℝ)..schQuad c B v, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro t ht
    apply schCut.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact ht.1.trans (le_abs_self _)
  rw [he]; simp

theorem schPotential_smooth (c : ℝ) (B : E →L[ℝ] E) :
    ContDiff ℝ ∞ (schPotential c B) :=
  schPrimitive_smooth.comp (contDiff_const.mul (B.contDiff.inner ℝ contDiff_id))

theorem schPotential_uniform [FiniteDimensional ℝ E] (c R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : E →L[ℝ] E, ‖B‖ ≤ R → ∀ v : E, ‖v‖ ≤ 1 →
      ‖fderiv ℝ (gradient (schPotential c B)) v‖ ≤ M := by
  apply schFamily_bound _ R
  change ContDiff ℝ 2 (fun p : (E →L[ℝ] E) × E => schPrimitive (c * ⟪p.1 p.2,p.2⟫))
  exact (schPrimitive_smooth.of_le (by norm_num)).comp
    (contDiff_const.mul ((contDiff_fst.clm_apply contDiff_snd).inner ℝ contDiff_snd))

end P21481
