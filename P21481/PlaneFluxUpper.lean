import P21481.PlaneFlux
import P21481.PlaneWeight
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeFlux_upper_le {c P y L C : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    (hpl : P ≤ L) (he : L^2 = 4*c*y) (hC : 0 ≤ C) (B : ℝ → ℝ → ℝ) (p : ℝ)
    (hb : planeTrace B p y ≤ C*Real.sqrt (1+|p|+L)) :
    ‖planeFlux c P B p y‖ ≤ 9696*C*P/(L*Real.sqrt L) * planeWeight L p := by
  have hp' := zero_lt_one.trans hp
  have hl := hp'.trans_le hpl
  have h1 : Real.sqrt (1+|p|+L) ≤ 2*(L+|p|)/Real.sqrt L := by
    rw [le_div_iff₀ (by positivity),← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul (by linarith [abs_nonneg p] : 1+|p|+L ≤ 2*(L+|p|))
      (le_add_of_nonneg_right (abs_nonneg p) (a:=L)) hl.le (by positivity)
    nlinarith [sq_nonneg (L+|p|)]
  have hk := planePhi_upper hc hy hp hpl he p
  refine (planeFlux_le c P B p hy).trans ((mul_le_mul hk
    (hb.trans (mul_le_mul_of_nonneg_left h1 hC)) (planeTrace_nonneg _ _ _) (by positivity)).trans ?_)
  unfold planeWeight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (planeK_lower_bound hl p) (by positivity : 0 ≤ L+|p|))
    (by positivity : 0 ≤ 9696*C*P/(L*Real.sqrt L)))
  exact le_of_eq (by field_simp; ring)

theorem planeFlux_upper_integral {c P y L C : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y)
    (hpl : P ≤ L) (he : L^2 = 4*c*y) (hC : 0 ≤ C) (B : ℝ → ℝ → ℝ)
    (hb : ∀ p, planeTrace B p y ≤ C*Real.sqrt (1+|p|+L)) :
    ‖∫ p, planeFlux c P B p y‖ ≤ 19392*C*P/Real.sqrt L := by
  have hl := (zero_lt_one.trans hp).trans_le hpl
  obtain ⟨hi,hm⟩ := planeWeight_mass hl
  have h := norm_integral_le_of_norm_le (hi.const_mul (9696*C*P/(L*Real.sqrt L)))
    (Eventually.of_forall fun p => planeFlux_upper_le hc hp hy hpl he hC B p (hb p))
  rw [integral_const_mul,hm] at h
  exact h.trans_eq (by field_simp; ring)

end
end P21481
