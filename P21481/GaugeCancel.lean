import P21481.GaugeMass
import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem gauge_cancel {c s : ℝ≥0∞} (hc : 0 < c) (hc' : c ≠ ∞)
    (hs : 0 < s) (hs' : s ≠ ∞) {d : ℕ} {b V A : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hbd : b < d) (hv : 0 ≤ V) (ha : 0 ≤ A)
    (hle : c * (s * (ENNReal.ofReal (gaugeMass d b) *
        (ENNReal.ofReal (((d:ℝ)+1)*d) * ENNReal.ofReal V))) ≤
      c * (s * (ENNReal.ofReal (gaugeMass d b / ((d:ℝ)-b)) *
        (ENNReal.ofReal (((d:ℝ)+1)*d) * ENNReal.ofReal A)))) :
    ((d:ℝ)-b) * V ≤ A := by
  have hm := gaugeMass_pos hd hb
  have hq := sub_pos.mpr hbd
  have ht := ENNReal.toReal_mono (by finiteness) hle
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal (div_pos hm hq).le,ENNReal.toReal_ofReal hv,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal (show 0 ≤ ((d:ℝ)+1)*d by positivity)] at ht
  have he := le_of_mul_le_mul_left (le_of_mul_le_mul_left ht
    (ENNReal.toReal_pos hc.ne' hc')) (ENNReal.toReal_pos hs.ne' hs')
  rw [div_mul_eq_mul_div,le_div_iff₀ hq] at he
  apply le_of_mul_le_mul_left _ (show 0 < gaugeMass d b * (((d:ℝ)+1)*d) by positivity)
  convert he using 1 <;> ring

end P21481
