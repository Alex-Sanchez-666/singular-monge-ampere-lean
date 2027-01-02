import P21481.SchauderUnit
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {H : E → F} {x y : E} {B J M : ℝ}

theorem schauder_pair_constants (hB : 0 < B) :
    ∃ q t C : ℝ, 2 ≤ q ∧ 0 < t ∧ t ≤ 1/4 ∧ 0 < C ∧
      2*B*q ≤ C ∧ 2*q ≤ C*t ∧ B * (1/q^2 + t) * (2*q) ≤ 1/2 := by
  let q := 8*B + 2
  have hq : 2 ≤ q := by unfold q; linarith
  have hp : 0 < q := by linarith
  let t := 1/q^2
  have ht : 0 < t := by unfold t; positivity
  have hl : t ≤ 1/4 := by
    unfold t
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  refine ⟨q,t,max (2*B*q) (2*q/t),hq,ht,hl,by positivity,le_max_left _ _,
    (div_le_iff₀ ht).mp (le_max_right _ _),?_⟩
  unfold t
  field_simp
  unfold q
  nlinarith

theorem schauder_pair_scale_choice {q t C d : ℝ} (hq : 2 ≤ q) (ht : 0 < t)
    (ht' : t ≤ 1/4) (hc : 2*q ≤ C*t) (hd : 0 < d) (hs : C * Real.sqrt d < 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ d ≤ r/2 ∧ Real.sqrt r = q * Real.sqrt d ∧
      d/r = 1/q^2 ∧ Real.sqrt r ≤ t := by
  have hp : 0 < q := by linarith
  have he : q * Real.sqrt d ≤ t := by
    have h := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg d)
    nlinarith [mul_lt_mul_of_pos_right hs ht]
  refine ⟨q^2*d,by positivity,?_,?_,?_,?_,?_⟩
  · have h : (q * Real.sqrt d)^2 ≤ (1/4:ℝ)^2 := by gcongr; exact he.trans ht'
    rw [mul_pow,Real.sq_sqrt hd.le] at h
    linarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ q^2 by nlinarith) hd.le]
  · rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  · field_simp
  · rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
end P21481
