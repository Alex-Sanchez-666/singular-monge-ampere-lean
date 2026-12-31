import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481

/-- Radial normalization after replacing the gauge potential by its b-th power. -/
noncomputable def gaugeMass (d : ℕ) (b : ℝ) : ℝ :=
  (1 / b) * Real.Gamma ((d:ℝ) / b)

theorem gaugeMass_pos {d : ℕ} {b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    0 < gaugeMass d b :=
  mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem gaugeMass_step {d : ℕ} {b : ℝ} (hb : 0 < b) (h : b < d) :
    (1 / b) * Real.Gamma (((d:ℝ) - b) / b) / b =
      gaugeMass d b / ((d:ℝ) - b) := by
  have hp := sub_pos.mpr h
  have he := Real.Gamma_add_one (div_pos hp hb).ne'
  rw [show ((d:ℝ) - b) / b + 1 = d / b by field_simp; ring] at he
  unfold gaugeMass
  rw [he]
  field_simp

end P21481
