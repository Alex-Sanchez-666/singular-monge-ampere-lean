import P21481.HeightSecantCutoff
import P21481.HeightGainConcave
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {x y : E}

theorem slope_height_cutoff [FiniteDimensional ℝ E] (hn : ∀ z, 0 ≤ u z)
    (h0 : u 0 = 0) {R : ℝ} (hb : sectionAt univ u 1 ⊆ closedBall (0:E) R)
    (hy : y ∈ slopes univ u x) {v w : ℝ} (hv : 0 ≤ v) (hw : v < w) :
    (heightGain u x v < heightGain u x w → y ∉ sectionAt univ u v) ∧
    (heightGain u x w < heightGain u x v → y ∈ sectionAt univ u w) := by
  obtain ⟨ha,hm⟩ := heightGain_max hn h0 hy
  have hs := height_secant_cutoff (heightGain_concave hn hb x) ha hv hw hm
  refine ⟨fun h hy' => (hs.1 h).not_ge (hy' x (mem_univ _)),?_⟩
  intro h z hz
  have hh := hy z hz
  rw [inner_sub_right] at hh
  linarith [hs.2 h]

end P21481
