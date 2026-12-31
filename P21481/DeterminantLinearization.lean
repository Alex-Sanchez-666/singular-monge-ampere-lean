import P21481.MeanCofactorLower
import P21481.MeanDifferentialBounds
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linearization as a functional on operators. Testing on v ⊗ v reads
the quadratic form of the coefficient matrix without choosing a basis. -/
theorem determinant_linearization {m R M : ℝ} (hm : 0 < m) (hr : 0 < R) (hM : 0 < M) :
    ∃ a > (0:ℝ), ∃ K > (0:ℝ), ∃ N > (0:ℝ),
    ∀ (D : Set E) (A B : E → E →L[ℝ] E) (r : ℝ), 0 < r →
    (∀ x ∈ D, (A x).det = (B x).det ∧
      (A x).toLinearMap.IsSymmetric ∧ (B x).toLinearMap.IsSymmetric ∧
      (∀ w, m*‖w‖^2 ≤ ⟪A x w,w⟫) ∧ (∀ w, m*‖w‖^2 ≤ ⟪B x w,w⟫) ∧
      ‖A x‖ ≤ R ∧ ‖B x‖ ≤ R ∧
      ∀ y ∈ D, ‖A x - A y‖ ≤ M * Real.sqrt (‖x-y‖/r) ∧
        ‖B x - B y‖ ≤ M * Real.sqrt (‖x-y‖/r)) →
    ∃ L : E → (E →L[ℝ] E) →L[ℝ] ℝ, ∀ x ∈ D,
      L x (B x - A x) = 0 ∧ ‖L x‖ ≤ K ∧
      (∀ v, a*‖v‖^2 ≤ L x ((innerSL ℝ v).smulRight v)) ∧
      ∀ y ∈ D, ‖L x - L y‖ ≤ N * Real.sqrt (‖x-y‖/r) := by
  let F := fun H : E →L[ℝ] E => H.det
  have hf : ContDiff ℝ 2 F := determinant_smooth.of_le (by simp)
  obtain ⟨K,hK,hb,hl⟩ := mean_differential_bounds hf R
  refine ⟨m^Module.finrank ℝ E*m/R^2,by positivity,K,hK,K*M,by positivity,?_⟩
  intro D A B r hpos h
  refine ⟨fun x => meanDifferential F (A x) (B x),?_⟩
  intro x hx
  obtain ⟨he,ha,hb',h1,h2,hA,hB,hxy⟩ := h x hx
  refine ⟨(mean_differential_eq (hf.of_le (by norm_num)) _ _).trans (sub_eq_zero.mpr he.symm),
    hb _ _ hA hB,mean_cofactor_lower hm hr ha hb' h1 h2 hA hB,?_⟩
  intro y hy
  obtain ⟨_,_,_,_,_,hc,hd,_⟩ := h y hy
  rw [mul_assoc]
  exact hl _ _ _ _ hA hB hc hd _ (by positivity) (hxy y hy).1 (hxy y hy).2

end P21481
