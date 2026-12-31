import P21481.InteriorSchauderHalf
import P21481.HessianSubOn
import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem schauder_equal_det (sch : InteriorSchauderHalf E)
    {m R M c : ℝ} (hm : 0 < m) (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ C > (0:ℝ), ∀ (x : E) (r : ℝ), 0 < r → ∀ V W : E → ℝ, ∀ J ≥ (0:ℝ),
      let D := ball x (c*r)
      let A := fderiv ℝ (gradient W)
      let B := fderiv ℝ (gradient V)
      (∀ y ∈ D, ContDiffAt ℝ 2 V y ∧ ContDiffAt ℝ 2 W y ∧ |V y - W y| ≤ J ∧
        (A y).det = (B y).det ∧ (A y).toLinearMap.IsSymmetric ∧ (B y).toLinearMap.IsSymmetric ∧
        (∀ w, m*‖w‖^2 ≤ ⟪A y w,w⟫) ∧ (∀ w, m*‖w‖^2 ≤ ⟪B y w,w⟫) ∧
        ‖A y‖ ≤ R ∧ ‖B y‖ ≤ R ∧
        ∀ z ∈ D, ‖A y - A z‖ ≤ M*Real.sqrt (‖y-z‖/r) ∧ ‖B y - B z‖ ≤ M*Real.sqrt (‖y-z‖/r)) →
      ∀ y ∈ ball x (c/2*r), |(V-W) y| + r*‖gradient (V-W) y‖ +
        r^2*‖fderiv ℝ (gradient (V-W)) y‖ ≤ C*J := by
  obtain ⟨a,ha,K,hK,N,hN,h⟩ := determinant_linearization (E := E) hm hR hM
  obtain ⟨C,hC,hs⟩ := sch a K N ha hK hN
  refine ⟨C/c^2,by positivity,?_⟩
  intro x r hr V W J hJ D A B hh
  obtain ⟨L,hL⟩ := h D A B r hr (fun y hy => (hh y hy).2.2.2)
  have he := hs x (c*r) (by positivity) (V-W) L J hJ (by
    intro y hy
    obtain ⟨hv,hw,hu,_⟩ := hh y hy
    obtain ⟨hl,hk,hq,hn⟩ := hL y hy
    refine ⟨hv.sub hw,hu,?_,hk,hq,?_⟩
    · rw [hessian_sub_on isOpen_ball (fun z hz => (hh z hz).1) (fun z hz => (hh z hz).2.1) hy]
      exact hl
    intro z hz
    exact (hn z hz).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_of_le_one_left hr.le hc'))) hN.le))
  intro y hy
  rw [show c/2*r = c*r/2 by ring] at hy
  have hh' := he y hy
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hc2 : c^2 ≤ c := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (hc2.trans hc') (abs_nonneg ((V-W) y)),
    mul_le_mul_of_nonneg_right hc2 (mul_nonneg hr.le (norm_nonneg (gradient (V-W) y)))]

end P21481
