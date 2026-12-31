import P21481.HeightGainMax
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

theorem heightGain_continuous [FiniteDimensional ℝ E] (hn : ∀ z, 0 ≤ u z)
    {R : ℝ} (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R) {v : ℝ} (hv : 0 ≤ v) :
    Continuous (fun x => heightGain u x v) := by
  have hc : ConvexOn ℝ univ (fun x => heightGain u x v) := by
    refine ⟨convex_univ,?_⟩
    intro p _ q _ a b ha hb' hab
    obtain ⟨z,hz,he⟩ := gain_attained hn hb (a • p + b • q) hv
    simp only [he,inner_add_right,real_inner_smul_right,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (le_heightGain hz p) ha,
      mul_le_mul_of_nonneg_left (le_heightGain hz q) hb',congrArg (fun c => c * v) hab]
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

end P21481
