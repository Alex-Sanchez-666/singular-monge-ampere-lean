import P21481.PlaneCutIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
namespace P21481

theorem plane_cut_green {H b : ℝ} {g r a d : ℝ → ℝ} (hh : 1 ≤ H) (hb : H ≤ b)
    (hl : IntegrableOn g (Ioc 0 H)) (hr : IntegrableOn r (Ioc 0 1))
    (he : IntegrableOn (g+a) (Ioi H)) (hf : IntegrableOn (r+d) (Ioi 1))
    (ha : IntegrableOn a (Ioc H b)) (hd : IntegrableOn d (Ioc 1 b))
    (hi : IntegrableOn (g-r) (Ioi 0)) (hz : (∫ y in Ioi 0, (g-r) y) = 0) :
    -(∫ y in Ioc 0 H, g y) + (∫ y in Ioc H b, a y) +
      (∫ y in Ioi b, a y-d y) - (∫ y in Ioc 1 b, d y) =
      (∫ y in Ioi H, (g+a) y) - (∫ y in Ioi 1, (r+d) y) - (∫ y in Ioc 0 1, r y) := by
  obtain ⟨hg,hg'⟩ := plane_cut_finite (zero_le_one.trans hh) hb hl he ha
  obtain ⟨hj,hj'⟩ := plane_cut_finite zero_le_one (hh.trans hb) hr hf hd
  have h1 := plane_cut_integral hb he
  have h2 := plane_cut_integral (hh.trans hb) hf
  rw [plane_cut_integral (zero_le_one.trans (hh.trans hb)) hi,integral_sub' hg hj] at hz
  have hu := he.mono_set (Ioi_subset_Ioi hb)
  have hv := hf.mono_set (Ioi_subset_Ioi (hh.trans hb))
  have hw := hi.mono_set (Ioi_subset_Ioi (zero_le_one.trans (hh.trans hb)))
  have ht : (∫ y in Ioi b, a y-d y) = (∫ y in Ioi b, (g+a) y) -
      (∫ y in Ioi b, (r+d) y) - ∫ y in Ioi b, (g-r) y := by
    rw [← integral_sub' hu hv,← integral_sub' (hu.sub hv) hw]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  linarith only [hz,hg',hj',h1,h2,ht]
end P21481
