import P21481.SectionUniformBounds
import P21481.PackedVolumeLe
import P21481.DepthTiltSlopes
import P21481.BoundaryNormal
import P21481.CompactModulusSubsequence
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}


theorem section_limit_domain {S : ℕ → Set E} {v : ℕ → E → ℝ} {G : E → ℝ}
    (hc : ∀ i, ConvexOn ℝ (S i) (v i)) (hg : Continuous G)
    (ht : ∀ x, Tendsto (fun i => -(S i).indicator (v i) x) atTop (𝓝 (G x))) :
    IsOpen {x | 0 < G x} ∧ ZeroBoundaryConvex {x | 0 < G x} (fun x => -G x) ∧
      ∀ x, 0 < G x → ∀ᶠ i in atTop, x ∈ S i := by
  have ho : IsOpen {x | 0 < G x} := isOpen_lt continuous_const hg
  have hi (x : E) (hx : 0 < G x) : ∀ᶠ i in atTop, x ∈ S i := by
    filter_upwards [(ht x).eventually (lt_mem_nhds hx)] with i h
    by_contra hn
    simp [indicator_of_notMem hn] at h
  have hlim (x : E) :
      Tendsto (fun i => (S i).indicator (v i) x) atTop (𝓝 (-G x)) := by
    simpa using (ht x).neg
  have he {x y : E} (hx : 0 < G x) (hy : 0 < G y) {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
      -G (a • x + b • y) ≤ a • (-G x) + b • (-G y) := by
    apply le_of_tendsto_of_tendsto (hlim _) (((hlim x).const_smul a).add ((hlim y).const_smul b))
    filter_upwards [hi x hx,hi y hy] with i hx' hy'
    rw [indicator_of_mem ((hc i).1 hx' hy' ha hb hab),indicator_of_mem hx',indicator_of_mem hy']
    exact (hc i).2 hx' hy' ha hb hab
  refine ⟨ho,⟨⟨?_,fun _ hx _ hy _ _ ha hb hab => he hx hy ha hb hab⟩,
    hg.neg.continuousOn,?_⟩,hi⟩
  · intro x hx y hy a b ha hb hab
    change 0 < G x at hx
    change 0 < G y at hy
    change 0 < G _
    have h := he hx hy ha hb hab
    simp only [smul_eq_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (G x) (G y)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (G x) (G y)) hb,
      congrArg (fun c => c * min (G x) (G y)) hab,lt_min hx hy]
  intro y hy
  have hl : 0 ≤ G y := closure_minimal
    (show {x | 0 < G x} ⊆ {x | 0 ≤ G x} from fun w h => (show 0 < G w from h).le)
    (isClosed_le continuous_const hg) hy.1
  have hu : ¬ 0 < G y := by
    rw [frontier,ho.interior_eq] at hy
    exact hy.2
  exact neg_eq_zero.mpr (le_antisymm (not_lt.mp hu) hl)
end P21481
