import P21481.ModelRadial
import Mathlib.Analysis.Calculus.MeanValue
open Set
namespace P21481

theorem euler_first_integral {f g h : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ r > 0, HasDerivAt f (g r) r)
    (hg : ∀ r > 0, HasDerivAt g (h r) r)
    (he : ∀ r > 0, r^2*h r + (1-a-b)*r*g r + a*b*f r = 0) :
    ∃ A : ℝ, ∀ r > 0, r*g r - b*f r = A*r^a := by
  let F := fun r : ℝ => (r*g r - b*f r) * r^(-a)
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt F 0 r := by
    have ht := (((hasDerivAt_id' r).mul (hg r hr)).sub ((hf r hr).const_mul b)).mul
      ((hasDerivAt_id' r).rpow_const (p := -a) (.inl hr.ne'))
    convert ht using 1
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [Real.rpow_sub hr,Real.rpow_one]
    field_simp
    linarith [congrArg (fun z => z*r^(-a)) (he r hr)]
  obtain ⟨A,hA⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0:ℝ)).isPreconnected
    (show DifferentiableOn ℝ F (Ioi 0) from fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun {r} hr => (hd r hr).deriv)
  refine ⟨A,fun r hr => ?_⟩
  rw [← hA r hr]
  unfold F
  rw [Real.rpow_neg hr.le,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

end P21481
