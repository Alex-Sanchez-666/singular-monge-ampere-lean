import P21481.PlaneTestLocal
import P21481.PlaneFluxMeasurable
import P21481.PlaneWeight
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_integrable {c P y C : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    {B : ℝ → ℝ → ℝ} (hm : StronglyMeasurable (fun p => B p y))
    (hn : StronglyMeasurable (fun p => deriv (B p) y))
    (hb : ∀ p, planeTrace B p y ≤ C*(1+|p|)) :
    Integrable (fun p => planeFlux c P B p y) := by
  let M := max P (Real.sqrt (4*c*y))
  have h := (planeWeight_mass one_pos).1.const_mul (19488*M^2*C)
  refine h.mono' (planeFlux_measurable hc hp hy hm hn).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hk := (planeTest_local hc hp hy (le_max_left P (Real.sqrt (4*c*y))) (le_max_right _ _) p).1
  have ht : 9744*M^2/(1+|p|)^3 ≤ 19488*M^2*planeK (1^2) p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (planeK_lower_bound one_pos p)
      (by positivity : 0 ≤ 19488*M^2))
    exact le_of_eq (by field_simp; ring)
  have hpos := planeK_pos (pow_pos (zero_lt_one : (0:ℝ)<1) 2) p
  refine (planeFlux_le c P B p hy).trans ((mul_le_mul (hk.trans ht) (hb p)
    (planeTrace_nonneg _ _ _) (by positivity)).trans_eq ?_)
  unfold planeWeight
  ring

end
end P21481
