import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace P21481

/-- The quadratic part in equation (HessianH), before the nonnegative angular term. -/
def rayQuadratic (l α s v : ℝ) : ℝ :=
  2 * l * (2 * l - 1) * s ^ 2 - 4 * l * α * s * v +
    α * (α + 1) * v ^ 2

theorem rayQuadratic_determinant (l α : ℝ) :
    (2 * l * (2 * l - 1)) * (α * (α + 1)) - (2 * l * α) ^ 2 =
      2 * l * α * (2 * l - 1 - α) := by ring

theorem rayQuadratic_complete_square (l α s v : ℝ) :
    (2 * l * (2 * l - 1)) * rayQuadratic l α s v =
      (2 * l * (2 * l - 1) * s - 2 * l * α * v) ^ 2 +
      (2 * l * α * (2 * l - 1 - α)) * v ^ 2 := by
  unfold rayQuadratic
  ring

theorem quadratic_positive (a b c s v : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (hne : s ≠ 0 ∨ v ≠ 0) :
    0 < a * s ^ 2 - 2 * b * s * v + c * v ^ 2 := by
  have hid : a * (a * s ^ 2 - 2 * b * s * v + c * v ^ 2) =
      (a * s - b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
  have hp : 0 < (a * s - b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by
    by_cases hv : v = 0
    · have hs : s ≠ 0 := hne.resolve_right (not_not.mpr hv)
      simpa [hv] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hs)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hv))
  nlinarith

/-- The positive definiteness asserted immediately after equation (HessianH). -/
theorem rayQuadratic_pos (l s v : ℝ) (hl : 3 ≤ l) (hne : s ≠ 0 ∨ v ≠ 0) :
    0 < rayQuadratic l (l - 2) s v := by
  have hl0 : 0 < l := by linarith
  have hl1 : 0 < 2 * l - 1 := by linarith
  have hA : 0 < 2 * l * (2 * l - 1) := by positivity
  have hD : 0 < 2 * l * (l - 2) * (2 * l - 1 - (l - 2)) := by
    have : 0 < l - 2 := by linarith
    have : 0 < 2 * l - 1 - (l - 2) := by linarith
    positivity
  have hdet : 0 < (2 * l * (2 * l - 1)) * ((l - 2) * (l - 2 + 1)) -
      (2 * l * (l - 2)) ^ 2 := by
    rw [rayQuadratic_determinant]
    exact hD
  have h := quadratic_positive (2*l*(2*l-1)) (2*l*(l-2))
    ((l-2)*(l-2+1)) s v hA hdet hne
  unfold rayQuadratic
  nlinarith

/-- Determinant of the two-dimensional Hessian block, with d=l+1 and α=l-2. -/
theorem ray_block_determinant (l w : ℝ) :
    ((l + 1) * (l + 2)) * (2*l + (l-2)*(l-1)*w^2) -
      ((l+1)*(l-2)*w)^2 =
      2*l*(l+1)*((l-2)*(1+w^2)+4) := by ring

theorem ray_block_determinant_u (l w u : ℝ) (hu : u ≠ 0)
    (hw : w ^ 2 = (1-u)/u) :
    ((l + 1) * (l + 2)) * (2*l + (l-2)*(l-1)*w^2) -
      ((l+1)*(l-2)*w)^2 =
      2*l*(l+1)*((l-2)/u+4) := by
  rw [ray_block_determinant, hw]
  field_simp
  ring

/-- Uniform positive bounds for the normalized determinant factor in (detH). -/
theorem ray_det_factor_bounds (l u : ℝ) (hl : 3 ≤ l)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < l - 2 ∧ l - 2 ≤ l - 2 + 4*u ∧ l - 2 + 4*u ≤ l + 2 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Uniform positive bounds for the normalized squared gradient in (detH). -/
theorem ray_gradient_factor_bounds (l u : ℝ) (hl : 3 ≤ l)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < (l-2)^2 ∧ (l-2)^2 ≤ (l-2)^2 + 4*l*(l-(l-2))*u ∧
      (l-2)^2 + 4*l*(l-(l-2))*u ≤ (l+2)^2 := by
  have hl0 : 0 ≤ l := by linarith
  have hlo : 0 < l - 2 := by linarith
  have hprod0 := mul_nonneg hl0 hu0
  have hprod1 := mul_nonneg hl0 (sub_nonneg.mpr hu1)
  constructor
  · exact sq_pos_of_pos hlo
  constructor <;> nlinarith


/-- The dimension-four density factor in equation (four). -/
noncomputable def fourDensityFactor (u : ℝ) : ℝ :=
  (1+4*u) / (Real.sqrt (1+24*u))^3

theorem fourDensityFactor_bounds (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1/25 ≤ fourDensityFactor u ∧ fourDensityFactor u ≤ 1 := by
  have hp : 0 < 1+24*u := by linarith
  have hs : 0 < Real.sqrt (1+24*u) := Real.sqrt_pos.mpr hp
  have hsc : 0 < (Real.sqrt (1+24*u))^3 := pow_pos hs 3
  have hbase : 0 ≤ 1+4*u := by linarith
  have hid : ((Real.sqrt (1+24*u))^3)^2 = (1+24*u)^3 := by
    calc
      ((Real.sqrt (1+24*u))^3)^2 = ((Real.sqrt (1+24*u))^2)^3 := by ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  have hupper : (1+4*u)^2 ≤ (1+24*u)^3 := by
    have h1 := mul_nonneg hu0 (show 0 ≤ 60 + 1712*u + 13824*u^2 by positivity)
    nlinarith
  have hlower : (1+24*u)^3 ≤ (25*(1+4*u))^2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hu1)
      (show 0 ≤ 13824*u^2 + 5552*u + 624 by positivity)
    nlinarith
  have hupper' : 1+4*u ≤ (Real.sqrt (1+24*u))^3 :=
    (sq_le_sq₀ hbase hsc.le).mp (by rwa [hid])
  have hlower' : (Real.sqrt (1+24*u))^3 ≤ 25*(1+4*u) :=
    (sq_le_sq₀ hsc.le (by positivity)).mp (by rwa [hid])
  unfold fourDensityFactor
  constructor
  · apply (le_div_iff₀ hsc).mpr
    linarith
  · apply (div_le_iff₀ hsc).mpr
    simpa using hupper'

theorem fourDensityFactor_zero : fourDensityFactor 0 = 1 := by
  norm_num [fourDensityFactor]

theorem fourDensityFactor_one : fourDensityFactor 1 = 1/25 := by
  have hs : Real.sqrt (25 : ℝ) = 5 := by norm_num
  norm_num [fourDensityFactor, hs]


theorem fourDensityFactor_eq_rpow (u : ℝ) (hu : 0 ≤ u) :
    fourDensityFactor u = (1+4*u) / (1+24*u)^((3:ℝ)/2) := by
  have hp : 0 ≤ 1+24*u := by positivity
  have hid : (Real.sqrt (1+24*u))^3 = (1+24*u)^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  exact congrArg (fun t => (1+4*u)/t) hid

private theorem four_cross_square (a b : ℝ) (hb : 0 ≤ b) :
    ((1+4*a)*(Real.sqrt (1+24*b))^3)^2 =
      (1+4*a)^2*(1+24*b)^3 := by
  calc
    _ = (1+4*a)^2*((Real.sqrt (1+24*b))^2)^3 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- The quotient in equation (four) decreases strictly on the full nonnegative axis. -/
theorem fourDensityFactor_strictAntiOn :
    StrictAntiOn fourDensityFactor (Set.Ici 0) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu
  have hv0 : 0 ≤ v := hv
  have ht : 0 < v-u := sub_pos.mpr huv
  have hsu : 0 < (Real.sqrt (1+24*u))^3 :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  have hsv : 0 < (Real.sqrt (1+24*v))^3 :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  have hpoly :
      (1+4*u)^2*(1+24*v)^3 - (1+4*v)^2*(1+24*u)^3 =
      (v-u)*(8*(1+4*u)*(1+24*u)^2*(8+12*u) +
        16*(1+24*u)*(107+816*u+1152*u^2)*(v-u) +
        13824*(1+4*u)^2*(v-u)^2) := by ring
  have hpos : 0 < (1+4*u)^2*(1+24*v)^3 - (1+4*v)^2*(1+24*u)^3 := by
    rw [hpoly]
    positivity
  have hsquare :
      ((1+4*v)*(Real.sqrt (1+24*u))^3)^2 <
      ((1+4*u)*(Real.sqrt (1+24*v))^3)^2 := by
    rw [four_cross_square v u hu0, four_cross_square u v hv0]
    linarith
  have hcross : (1+4*v)*(Real.sqrt (1+24*u))^3 <
      (1+4*u)*(Real.sqrt (1+24*v))^3 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hsquare
  exact (div_lt_div_iff₀ hsv hsu).mpr hcross

end P21481
