import P21481.RayMonoSecond
import P21481.RadialScalarBounds
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e y : E}

noncomputable def radialEnergy (e y v : E) :=
  ‖v‖^2/‖y‖^2 + (⟪e,v⟫/⟪e,y⟫)^2

noncomputable def radialUpper (l a : ℕ) : ℝ :=
  2*(l:ℝ) + 8*(l:ℝ)^2 + 2*((a:ℝ)+1)^2 + a

theorem radial_estimates {l a : ℕ} (ha : 0 < a) (hl : a+1 < l)
    (hb : 0 < ⟪e,y⟫) (v : E) :
    let J := radialEnergy e y v
    let K := radialUpper l a
    1/(l:ℝ)*J ≤ radialRatio e l a y v ∧ radialRatio e l a y v ≤ K*J ∧
      (rayLog e l a y v - ⟪e,v⟫/⟪e,y⟫)^2 ≤ K*J := by
  have hy := ray_ne_zero hb
  have hs : (⟪y,v⟫/‖y‖^2)^2 ≤ ‖v‖^2/‖y‖^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    rw [sq_abs,mul_pow] at h
    rw [div_pow]
    field_simp
    linarith
  have hlog : rayLog e l a y v = 2*(l:ℝ)*(⟪y,v⟫/‖y‖^2)-(a:ℝ)*(⟪e,v⟫/⟪e,y⟫) := by
    simp only [rayLog,sub_apply,smul_apply,
      smul_eq_mul,innerSL_apply_apply]
    ring
  intro J K
  rw [radialRatio,hlog]
  exact radial_scalar_bounds (a:=(a:ℝ)) (l:=(l:ℝ)) (t:=⟪e,v⟫/⟪e,y⟫)
    (by exact_mod_cast ha) (by exact_mod_cast (show a+2 ≤ l by omega)) hs
end P21481
