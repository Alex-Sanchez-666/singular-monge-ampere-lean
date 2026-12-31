import P21481.SlopeHeightBounded
import P21481.GainBallBound
import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

/-- Raising a small contact height to δ costs at most δ. Above δ the
Hausdorff error only contributes the rank norm times the error. -/
theorem potential_comparison {u f : E → ℝ} (hc : ConvexOn ℝ univ u)
    (hn : ∀ z, 0 ≤ u z) (h0 : u 0 = 0)
    (A B : ℝ → NonemptyCompacts E)
    (ha : ∀ v > 0, (A v:Set E) = sectionAt univ u v)
    (hb : ∀ v > 0, (B v:Set E) = sectionAt univ f v)
    {δ M η : ℝ} (hd : 0 < δ) (hm : δ ≤ M)
    (he : ∀ v ∈ Icc δ M, dist (A v) (B v) ≤ η)
    (x : E) (hx : bodyGain (A M) x 0 < M) :
    u x ≤ f x + δ + η * ‖x‖ := by
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_univ hc (mem_univ x)
  have hp := hd.trans_le hm
  have ht (z : E) (hz : z ∈ sectionAt univ u M) : ⟪z,x⟫ < M := by
    rw [← ha M hp] at hz
    have h : ⟪z,x⟫ - 0 ≤ bodyGain (A M) x 0 := (bodyGain_greatest _ _ _).2 ⟨z,hz,rfl⟩
    linarith
  obtain ⟨v,hv,hyv,hu⟩ := slope_height_bounded hn h0 hy hp ht
  let w := max δ v
  have hw : w ∈ Icc δ M := ⟨le_max_left _ _,max_le hm hv.2⟩
  have hw' := hd.trans_le hw.1
  have hmem : y ∈ (A w:Set E) := by
    rw [ha w hw']
    exact sectionAt_mono (le_max_right δ v) hyv
  have h1 : ⟪y,x⟫ - 0 ≤ bodyGain (A w) x 0 := (bodyGain_greatest _ _ _).2 ⟨y,hmem,rfl⟩
  have h2 := bodyGain_le_dist (A w) (B w) x 0
  have h3 := gain_le_potential (hb w hw') x
  have h4 := mul_le_mul_of_nonneg_right (he w hw) (norm_nonneg x)
  have h5 : w ≤ δ + v := max_le (le_add_of_nonneg_right hv.1) (le_add_of_nonneg_left hd.le)
  linarith

end P21481
