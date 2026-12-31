import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set
namespace P21481

/-- Bounds for the radial density and a uniform modulus on the fixed annulus. -/
theorem annular_density_bounds {K p : ℝ} (hk : 0 < K) (hp : p ≤ 0) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∃ M > (0:ℝ),
      (∀ t ∈ Icc (1/2:ℝ) 2, a ≤ K*t^p ∧ K*t^p ≤ b) ∧
      ∀ t ∈ Icc (1/2:ℝ) 2, ∀ s ∈ Icc (1/2:ℝ) 2,
        |K*t^p - K*s^p| ≤ M * |t-s| := by
  let M := K * (|p| * (1/2:ℝ)^(p-1)) + 1
  refine ⟨K*2^p,by positivity,K*(1/2:ℝ)^p,by positivity,M,by unfold M; positivity,?_,?_⟩
  · intro t ht
    have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht' ht.2 hp) hk.le,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 hp) hk.le⟩
  intro t ht s hs
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm t s]
    exact this s hs t ht (le_of_not_ge h)
  have hd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivWithinAt (fun u : ℝ => K*u^p) (K*(p*x^(p-1))) (Icc s t) x := by
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) (hs.1.trans hx.1)
    simpa only [one_mul] using (((hasDerivAt_id' x).rpow_const (p := p) (.inl hx'.ne')).const_mul K).hasDerivWithinAt (s := Icc s t)
  have hb (x : ℝ) (hx : x ∈ Ico s t) : ‖K*(p*x^(p-1))‖ ≤ M := by
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) (hs.1.trans hx.1)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hk,abs_of_pos (by positivity : 0 < x^(p-1))]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (hs.1.trans hx.1) (by linarith : p-1 ≤ 0))
      (abs_nonneg p)) hk.le) (le_add_of_nonneg_right zero_le_one)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (right_mem_Icc.mpr h)

end P21481
