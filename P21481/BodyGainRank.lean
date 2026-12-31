import P21481.BodyGain
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodyGain_rank_continuous [FiniteDimensional ℝ E] (K : NonemptyCompacts E) (v : ℝ) :
    Continuous (fun x => bodyGain K x v) := by
  have hc : ConvexOn ℝ univ (fun x => bodyGain K x v) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    obtain ⟨z,hz,he⟩ := (bodyGain_greatest K (a • x + b • y) v).1
    have h (p : E) : ⟪z,p⟫ - v ≤ bodyGain K p v := (bodyGain_greatest K p v).2 ⟨z,hz,rfl⟩
    change ⟪z,a • x + b • y⟫ - v = _ at he
    simp only [inner_add_right,real_inner_smul_right,smul_eq_mul] at he ⊢
    linarith [mul_le_mul_of_nonneg_left (h x) ha,mul_le_mul_of_nonneg_left (h y) hb,
      congrArg (fun c => c * v) hab]
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

end P21481
