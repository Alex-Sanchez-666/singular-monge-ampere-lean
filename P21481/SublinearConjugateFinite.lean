import P21481.SublinearPowerBound
import P21481.OpenConjugate
import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sublinear_conjugate_finite {D : Set E} {G : E → ℝ}
    (hn : ∀ y ∈ D, 0 ≤ G y) {C γ : ℝ} (hC : 0 ≤ C) (hg : γ < 1) (hg0 : 0 ≤ γ)
    (hr : ∀ v : ℝ, 1 ≤ v → ∀ y ∈ D, G y ≤ v → ‖y‖ ≤ C * v ^ γ) :
    FiniteConjugate D G := by
  intro x
  obtain ⟨M,_,hm⟩ := sublinear_power_bound hg hg0 (C * ‖x‖) (by positivity)
  refine ⟨M+1,?_⟩
  rintro _ ⟨⟨y,hy⟩,rfl⟩
  change ⟪y,x⟫ - G y ≤ M+1
  have ht : 1 ≤ G y + 1 := le_add_of_nonneg_left (hn y hy)
  have he := hr _ ht y hy (by linarith)
  linarith [hm _ ht,(real_inner_le_norm y x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg x))]

end P21481
