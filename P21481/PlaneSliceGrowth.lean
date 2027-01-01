import P21481.PlaneSourceNear
import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_slice_growth (h : PlaneCoordinates U X Y T)
    {t C y : ℝ} (ht : 1 ≤ t) (hc : 1 ≤ C) (hy : y ∈ Ioc (0:ℝ) ((t^4)^2))
    (hn : ∀ q : ℝ, |q| ≤ 2*t^4 → |T q 0| ≤ C*t^6)
    (hm : ∀ q u : ℝ, |q| ≤ 2*t^4 → |u| ≤ (t^4)^2 → |Y (T q u,u)| ≤ C*t^2) :
    (∫ p in Icc (-(t^4)) (t^4), |planeNearFlux T y p|) ≤ 22*C*t^7/Real.sqrt y := by
  have ht0 := zero_lt_one.trans_le ht
  have hc0 := zero_lt_one.trans_le hc
  have hs := Real.sqrt_pos.mpr hy.1
  have hsl := Real.sqrt_le_iff.mpr ⟨show 0 ≤ t^4 by positivity,hy.2⟩
  have ha := (plane_near_L1 h hs hsl hn (M:=C*t^2) (fun q u hq hu =>
    hm q u hq (hu.trans (by rw [Real.sq_sqrt hy.1.le]; exact hy.2)))).2
  rw [Real.sq_sqrt hy.1.le] at ha
  have hb : Real.sqrt (C*t^6) ≤ C*t^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  apply ha.trans
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*t^4 by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ C*t^6 by positivity)]

end
end P21481
