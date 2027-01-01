import P21481.PlaneCutGreen
namespace P21481

theorem plane_balance_bound {N I R J E F G Z A D K : ℝ}
    (he : -N + I + R - J = E - F - G)
    (hE : |E| ≤ D) (hF : |F| ≤ D) (ha : 0 < A)
    (hm : |-N + I + R - J - Z| ≤ K*(1+A)) :
    |Z| ≤ (K+2*D+|G|)*(1+A) := by
  have hd := (abs_nonneg _).trans hE
  have hb : 0 ≤ (2*D+|G|)*A := mul_nonneg (by linarith [abs_nonneg G]) ha.le
  have hg := abs_le.mp (le_refl |G|)
  rw [abs_le] at hE hF hm ⊢
  constructor <;> linarith only [he,hE,hF,hm,hg,hb]
end P21481
