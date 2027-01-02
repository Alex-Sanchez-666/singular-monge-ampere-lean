import P21481.CompactPushLimit
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem dir_finite (hk : IsCompact K) (hu : ContinuousOn u K) :
    FiniteConjugate K u := by
  intro y
  obtain ⟨b,hb⟩ := hk.bddAbove_image
    (show ContinuousOn (fun x => ⟪x,y⟫ - u x) K from
      (continuousOn_id.inner continuousOn_const).sub hu)
  refine ⟨b,?_⟩
  rintro _ ⟨x,rfl⟩
  exact hb ⟨x,x.property,rfl⟩

theorem dir_dual_continuous (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) : Continuous (openConjugate K u) := by
  exact continuousOn_univ.mp ((open_conjugate_convex (dir_finite hk hu) hne).continuousOn isOpen_univ)

omit [FiniteDimensional ℝ E] in
theorem dir_diff_bounds (hk : IsCompact K) (hu : ContinuousOn u K)
    (hf : ContinuousOn f K) {t : ℝ} (ht : 0 < t) {x z y : E}
    (hx : x ∈ K) (hy : y ∈ slopes K u x)
    (hz : z ∈ K) (hw : y ∈ slopes K (fun a => u a - t * f a) z) :
    f x ≤ (openConjugate K (fun a => u a - t * f a) y - openConjugate K u y) / t ∧
    (openConjugate K (fun a => u a - t * f a) y - openConjugate K u y) / t ≤ f z := by
  have h := dir_finite hk hu
  have h' : FiniteConjugate K (fun a => u a - t * f a) := dir_finite hk (hu.sub (continuousOn_const.mul hf) :
    ContinuousOn (fun a => u a - t * f a) K)
  constructor
  · rw [le_div_iff₀ ht,(open_conjugate_pair h hx hy).1]
    linarith [open_conjugate_lower h' y hx]
  · rw [div_le_iff₀ ht,(open_conjugate_pair h' hz hw).1]
    linarith [open_conjugate_lower h y hz]
end P21481
