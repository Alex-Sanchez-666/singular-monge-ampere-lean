import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
open Set MeasureTheory
open scoped ContDiff
namespace P21481
open Real

noncomputable def smoothPlus (x : ℝ) : ℝ :=
  (1 - ∫ t in (0:ℝ)..1, smoothTransition t) + ∫ t in (0:ℝ)..x, smoothTransition t

theorem smoothPlus_deriv (x : ℝ) : HasDerivAt smoothPlus (smoothTransition x) x := by
  have hc := smoothTransition.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem smoothPlus_smooth : ContDiff ℝ ∞ smoothPlus := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (smoothPlus_deriv x).differentiableAt,?_⟩
  rw [show deriv smoothPlus = smoothTransition from funext fun x => (smoothPlus_deriv x).deriv]
  exact smoothTransition.contDiff

theorem smoothPlus_left {x : ℝ} (h : x ≤ 0) : smoothPlus x = smoothPlus 0 := by
  have he : (∫ t in (0:ℝ)..x, smoothTransition t) = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_comm,uIcc_of_le h]
    exact fun _ ht => smoothTransition.zero_of_nonpos ht.2
  simp [smoothPlus,he]

theorem smoothPlus_right {x : ℝ} (h : 1 ≤ x) : smoothPlus x = x := by
  have he : (∫ t in (1:ℝ)..x, smoothTransition t) = ∫ _ in (1:ℝ)..x, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun _ ht => smoothTransition.one_of_one_le ht.1
  have hc := smoothTransition.continuous
  unfold smoothPlus
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 x),he]
  simp
  ring

theorem smoothPlus_nonneg (x : ℝ) : 0 ≤ smoothPlus x := by
  have hc := smoothTransition.continuous
  have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hc.intervalIntegrable 0 1)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun t _ => smoothTransition.le_one t)
  simp only [intervalIntegral.integral_const, sub_zero,one_smul] at h
  rcases le_total x 0 with hx|hx
  · rw [smoothPlus_left hx]
    simpa [smoothPlus] using sub_nonneg.mpr h
  exact add_nonneg (sub_nonneg.mpr h) (intervalIntegral.integral_nonneg hx
    (fun t _ => smoothTransition.nonneg t))
end P21481
