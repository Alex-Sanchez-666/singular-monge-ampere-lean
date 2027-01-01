import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem baseSupport_smul_le {J : Set E} (hk : IsCompact J) (hj : J.Nonempty)
    (z : E) {t : ℝ} (ht : 0 ≤ t) :
    baseSupport J (t • z) ≤ t * baseSupport J z := by
  apply csSup_le (hj.image _)
  rintro _ ⟨p,hp,rfl⟩
  change ⟪p,t • z⟫ ≤ _
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (le_baseSupport hk hp z) ht

omit [FiniteDimensional ℝ E] in
theorem finite_conjugate_power (V : Submodule ℝ E) {H : E → ℝ} {c β : ℝ}
    (hc : 0 < c) (hb : 0 < β)
    (hh : ∀ x ∈ V, H x = c * ‖x‖ ^ (1+β)) :
    FiniteConjugate (V : Set E) H := by
  intro p
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0:ℝ)).and ((tendsto_rpow_atTop hb).eventually
      (eventually_ge_atTop (‖p‖/c))))
  refine ⟨R*‖p‖,?_⟩
  rintro _ ⟨y,rfl⟩
  change ⟪(y:E),p⟫ - H y ≤ _
  rw [hh y y.property]
  have h := real_inner_le_norm (y:E) p
  by_cases hy : ‖(y:E)‖ ≤ R
  · exact (sub_le_self _ (by positivity)).trans
      (h.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
  have hp := (div_le_iff₀ hc).mp (hR _ (lt_of_not_ge hy).le).2
  have hpos : 0 < ‖(y:E)‖ := (hR R le_rfl).1.trans_lt (lt_of_not_ge hy)
  rw [Real.rpow_add hpos,Real.rpow_one]
  have hR' := mul_nonneg (hR R le_rfl).1 (norm_nonneg p)
  linarith [mul_le_mul_of_nonneg_left hp hpos.le]

end P21481
