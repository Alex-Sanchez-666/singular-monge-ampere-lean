import P21481.PlaneLogWeighted
import P21481.PlaneSlopeMoment
import P21481.PlaneHeightFubini
open MeasureTheory Set
namespace P21481

theorem plane_low_model {P Y C : ℝ} (hp : 0 < P) (hc : 1 ≤ C)
    {q : ℝ → ℝ} (hq : Measurable q) (ha : 0 < planeA q P)
    (hy : P * planeA q P ≤ Y)
    (hg : ∀ p, |q p|/(P*planeA q P) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    Integrable (fun z : ℝ × ℝ => deriv (planeK (P^2)) z.1 * Real.arsinh (q z.1/z.2))
      (volume.prod (volume.restrict (Ioc 0 Y))) ∧
    |-(∫ y in Ioc 0 Y, ∫ p, deriv (planeK (P^2)) p * Real.arsinh (q p/y)) -
      planeA q P * Real.log (Y/(P*planeA q P))| ≤ 96*(1+C*(C+8))*planeA q P := by
  let B := P*planeA q P
  have hb : 0 < B := mul_pos hp ha
  let k := deriv (planeK (P^2))
  let L := Real.log (Y/B)
  obtain ⟨hi,he⟩ := plane_log_weighted hp hb hy hc hq hg
  have hj := (plane_slope_moment hp hb hc hq hg).1.mul_const L
  have hm : Integrable (fun p => k p * planeHeightPrimitive (q p) Y) := by
    apply (hi.add hj).congr
    filter_upwards with p
    simp only [Pi.add_apply,k,L]
    ring
  obtain ⟨hprod,hf⟩ := plane_height_fubini (hb.trans_le hy) hq (measurable_deriv _) hm
  refine ⟨hprod,?_⟩
  have hh : (fun p => k p * (planeHeightPrimitive (q p) Y - q p * L)) =
      (fun p => k p * planeHeightPrimitive (q p) Y - k p * q p * L) := by
    funext p
    ring
  change |∫ p, k p * (planeHeightPrimitive (q p) Y - q p * L)| ≤ _ at he
  rw [hh,integral_sub hm hj,integral_mul_const] at he
  change |-(∫ y in Ioc 0 Y, ∫ p, k p * Real.arsinh (q p/y)) - planeA q P * L| ≤ _
  rw [hf,show planeA q P = -(∫ p, k p * q p) from rfl,neg_mul,neg_sub_neg,abs_sub_comm]
  exact he.trans_eq (by unfold B planeA k; field_simp)
end P21481
