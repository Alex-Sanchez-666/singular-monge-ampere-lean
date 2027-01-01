import P21481.PlaneKernelConvolution
import P21481.PlaneKernelHorizontal
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_far_translation {L r : ℝ} (hl : 0 < L) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 2 * planeK (L^2) x)
    (hb : ∀ x, |f x| ≤ 8*L^2/(L+|x|)^3)
    (p q : ℝ) (hq : (L+|p|)/2 ≤ |q|) :
    ‖(f (p-q) - f p) * planeK (r^2) q‖ ≤
      800*L/(L+|p|)^3 * (|q| * planeK (r^2) q) +
      8*r^2/(L+|p|)^3 * planeK (L^2) (p-q) := by
  have h1 : |f p| ≤ 800*L/(L+|p|)^3 * |q| := by
    refine (hb p).trans ?_
    field_simp
    linarith [abs_nonneg p]
  have h2 : planeK (r^2) q ≤ 4*r^2/(L+|p|)^3 := by
    let t := Real.sqrt (q^2+r^2)
    have ht : 0 < t := by unfold t; positivity
    have he : t^2 = q^2+r^2 := Real.sq_sqrt (by positivity)
    have htq : |q| ≤ t := by nlinarith [sq_abs q,sq_nonneg r]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ L+|p|) (by linarith : L+|p| ≤ 2*t) 3
    change r^2/(2*t^3) ≤ _
    field_simp
    nlinarith only [h]
  have hk := (planeK_pos (pow_pos hr 2) q).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hk).trans ?_
  rw [add_mul]
  have ha := mul_le_mul (hf (p-q)) h2 hk ((abs_nonneg _).trans (hf (p-q)))
  have hb' := mul_le_mul_of_nonneg_right h1 hk
  exact (add_le_add ha hb').trans_eq (by ring)

end
end P21481
