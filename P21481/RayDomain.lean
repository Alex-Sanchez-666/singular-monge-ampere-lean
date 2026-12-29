import P21481.RayRatio
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

noncomputable def rayDomain (e : E) (a : ℕ) : Set E :=
  {z | 0 < ⟪e,z⟫ ∧ ‖rayF e a z‖ < 1}

theorem rayF_monomials (a : ℕ) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    ‖rayF e a y‖^2 = (a:ℝ)^2 * rayMono e (2*a+4) (2*a+2) y +
      8*((a:ℝ)+2)*rayMono e (2*a+3) (2*a) y := by
  have hy := ray_ne_zero hb
  rw [rayF_sq a he hb]
  unfold rayL rayH rayU rayMono
  simp only [inv_pow,pow_add,pow_mul]
  field_simp
  ring

theorem rayDomain_lower {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) (hb : 0 < ⟪e,y⟫) :
    (‖y‖^2)^(a+2) ≤ ‖rayF e a y‖ * ⟪e,y⟫^(a+1) := by
  have h := (rayF_ratio_bounds a he hb).1
  have hn : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hle := (le_div_iff₀ (rayL_pos a hb)).mp (hn.trans h)
  rw [one_mul,rayL,rayH,rayMono,inv_pow] at hle
  rw [pow_succ ⟪e,y⟫ a]
  field_simp at hle
  linarith
end P21481
