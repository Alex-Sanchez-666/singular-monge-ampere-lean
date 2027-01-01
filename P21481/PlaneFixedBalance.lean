import P21481.PlaneFixedIntegral
import P21481.PlaneFixedChange
import P21481.PlaneFixedCompact
import P21481.PlaneFixedSplit
import P21481.PlaneAxisQuadratic
open MeasureTheory Set Filter
namespace P21481

theorem plane_fixed_balance {q : ℝ → ℝ} (hm : Monotone q) (hq : Continuous q)
    (hp : PlaneRayGrowth q) (hn : PlaneRayGrowth (fun x => -q (-x)))
    {c : ℝ} (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ᶠ P in atTop,
      |(∫ y in Ioc 1 (planeCrossHeight c P), planeSmoothedMoment c 1 y q/y) -
        2*(∫ s in Ioc 1 P, planeA q s/s)| ≤ K := by
  obtain ⟨M,hM,hg⟩ := plane_axis_quadratic hm hq hp hn
  obtain ⟨D,hD,h⟩ := plane_fixed_integral hm hq hp hn
  obtain ⟨R,hR,hr,h0⟩ := (h.and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop (Real.sqrt (4*c))))).exists
  have hr' := zero_lt_one.trans_le hr
  let b := planeCrossHeight c R
  have hb : 1 ≤ b := (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
    (by rw [one_mul]; exact (Real.sqrt_le_iff.mp h0).2)
  let f := fun y => planeSmoothedMoment c 1 y q/y
  let g := fun y => planeA q (Real.sqrt (4*c*y))/y
  let a := fun s => planeA q s/s
  let E := (∫ y in Ioc 1 b, f y) - 2*(∫ s in Ioc 1 R, a s)
  refine ⟨1+|D*planeA q R|+|E|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with P hP
  let t := planeCrossHeight c P
  have ht : b ≤ t := by unfold b t planeCrossHeight; gcongr
  have hi : IntegrableOn f (Ioc 1 t) := (plane_fixed_compact hc hq hM hg (hb.trans ht)).1
  have ha : IntegrableOn a (Ioc 1 P) := (plane_fixed_compact hc hq hM hg (hr.trans hP)).2
  have hu := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (ha.mono_set (Ioc_subset_Ioc_right hP)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mpr (ha.mono_set (Ioc_subset_Ioc_left hr)))
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hP,
    intervalIntegral.integral_of_le (hr.trans hP)] at hu
  have he := hR c hc
  have hdiff : IntegrableOn (fun y => f y-g y) (Ioi b) ∧
      (∫ y in Ioi b, |f y-g y|) ≤ D*planeA q R := by
    unfold f g
    simp_rw [← sub_div]
    exact he
  have hs := plane_fixed_split hb ht hi hdiff.1 hdiff.2
  have hx : (∫ y in Ioc b t, g y) = 2*(∫ s in Ioc R P, a s) :=
    plane_fixed_change hc hr' hP (planeA q)
  change |(∫ y in Ioc 1 t, f y) - 2*(∫ s in Ioc 1 P, a s)| ≤ _
  rw [hx] at hs
  have he' := abs_le.mp (le_refl |E|)
  unfold E at he' ⊢
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [hs,he',hu,le_abs_self (D*planeA q R)]
end P21481
