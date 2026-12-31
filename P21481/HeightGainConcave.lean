import P21481.HeightGainMax
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

theorem heightGain_concave [FiniteDimensional ℝ E] (hn : ∀ z, 0 ≤ u z)
    {R : ℝ} (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R) (x : E) :
    ConcaveOn ℝ (Ici 0) (heightGain u x) := by
  refine ⟨convex_Ici _,?_⟩
  intro v hv w hw a b ha hb' hab
  obtain ⟨y,hy,he⟩ := gain_attained hn hb x hv
  obtain ⟨z,hz,hf⟩ := gain_attained hn hb x hw
  have hm : a • y + b • z ∈ sectionAt univ u (a • v + b • w) := by
    intro q hq
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hy q hq) ha,
      mul_le_mul_of_nonneg_left (hz q hq) hb',congrArg (fun c => c * u q) hab]
  rw [he,hf]
  apply le_trans _ (le_heightGain hm x)
  simp only [inner_add_left,real_inner_smul_left,smul_eq_mul]
  linarith

end P21481
