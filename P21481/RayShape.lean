import P21481.RayClosure
import P21481.RayChord
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayF_monomials_zero (a : ℕ) (he : ‖e‖ = 1) (hb : y = 0 ∨ 0 < ⟪e,y⟫) :
    ‖rayF e a y‖^2 = (a:ℝ)^2 * rayMono e (2*a+4) (2*a+2) y +
      8*((a:ℝ)+2)*rayMono e (2*a+3) (2*a) y := by
  rcases hb with rfl|h
  · simp [rayF,rayD,rayMono]
  exact rayF_monomials a he h

theorem rayDomain_chord {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) {x : E}
    (hx : x ∈ closure (rayDomain e a)) (hy : y ∈ closure (rayDomain e a)) (hne : x ≠ y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) :
    s • x + t • y ∈ rayDomain e a := by
  obtain ⟨h1,hx'⟩ := rayDomain_closure ha he hx
  obtain ⟨h2,hy'⟩ := rayDomain_closure ha he hy
  have hz : 0 < ⟪e,s • x + t • y⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rcases h1 with rfl|h1 <;> rcases h2 with rfl|h2
    · exact (hne rfl).elim
    · simpa using mul_pos ht h2
    · simpa using mul_pos hs h1
    · positivity
  refine ⟨hz,?_⟩
  have hi : ‖rayF e a (s • x + t • y)‖^2 <
      s * ‖rayF e a x‖^2 + t * ‖rayF e a y‖^2 := by
    rw [rayF_monomials a he hz,rayF_monomials_zero a he h1,rayF_monomials_zero a he h2]
    have hf := rayMono_chord (show 2*a+2 < 2*a+4 by omega) h1 h2 hne hs ht hst hz
    have hg := rayMono_chord (show 2*a < 2*a+3 by omega) h1 h2 hne hs ht hst hz
    linarith only [mul_lt_mul_of_pos_left hf (by positivity : 0 < (a:ℝ)^2),
      mul_lt_mul_of_pos_left hg (by positivity : 0 < 8*((a:ℝ)+2))]
  have hlo := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hs.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) ht.le)
  nlinarith only [hi,hlo,hst,sq_nonneg (‖rayF e a (s • x + t • y)‖ - 1)]

theorem rayDomain_strict {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) :
    StrictConvex ℝ (closure (rayDomain e a)) := by
  intro x hx y hy hne s t hs ht hst
  exact interior_maximal subset_closure (rayDomain_open e a)
    (rayDomain_chord ha he hx hy hne hs ht hst)

theorem rayDomain_convex {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) :
    Convex ℝ (rayDomain e a) := by
  intro x hx y hy s t hs ht hst
  rcases hs.eq_or_lt with h|hs
  · simp [← h] at hst
    simpa [← h,hst] using hy
  rcases ht.eq_or_lt with h|ht
  · simp [← h] at hst
    simpa [← h,hst] using hx
  by_cases hn : x = y
  · rw [hn,← add_smul,hst,one_smul]
    exact hy
  exact rayDomain_chord ha he (subset_closure hx) (subset_closure hy) hn hs ht hst
end P21481
