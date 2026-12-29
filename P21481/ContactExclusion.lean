import P21481.ExtensionUpper
import P21481.ExtensionLower
import P21481.OneSided
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem no_exposed_contact (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (hne : X.Nonempty) {y : E} (hy : y ∈ closure X)
    (hball : ∃ x ∈ ball (0:E) 1, x ∈ slopes (closure X) (dualBall u) y)
    (hpair : (slopes (closure X) (dualBall u) y).Nontrivial)
    {e : E} (he : e ∈ slopes univ (dualBall u) y) (he0 : e ≠ 0) :
    ∀ q, ¬ ExposesAt (slopes (closure X) (dualBall u) y) e q := by
  have hB := interior_maximal (ball_in_ext X hc) isOpen_ball
  have hnorm := dual_rank_norm hc he
  have hi : e ∈ interior (extDomain X u) := by
    rcases hnorm.lt_or_eq with h|h
    · exact hB (by simpa using h)
    have hout := no_forward_support hc hlaw ho hX hb h he one_pos
    rw [one_smul] at hout
    exact ext_sphere_interior hc hne hX hy h hout
  have hcl : e ∈ closure (ball (0:E) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    exact hnorm
  let v := fun z => extQuantile X u z - 1 * (⟪y,z-(0:E)⟫ + -dualBall u y)
  have hv : ConvexOn ℝ (extDomain X u) v :=
    affine_tilt_convex (ext_convex u hne) 0 y 1 (-dualBall u y)
  have hn (z : E) (hz : z ∈ extDomain X u) : 0 ≤ v z := by
    unfold v
    rw [sub_zero,one_mul,sub_nonneg,← sub_eq_add_neg]
    exact ext_lower hz hy
  have heq : slopes (closure X) (dualBall u) y = {z ∈ extDomain X u | v z = 0} := by
    rw [ext_contact hy]
    ext z
    simp only [v,sub_zero,one_mul,sub_eq_zero,← sub_eq_add_neg]
  have hem : e ∈ slopes (closure X) (dualBall u) y := fun z _ => he z trivial
  obtain ⟨z,hz,hze⟩ := hpair.exists_ne e
  obtain ⟨x,hx,hxy⟩ := hball
  rw [heq] at hem hz hxy ⊢
  refine one_sided_localization μ hv hn hi hem.2 ⟨z,hz.1,hz.2,hze⟩
    isOpen_ball (convex_ball _ _) hB hcl ⟨x,hx,hxy.2⟩ ?_ ?_
  · intro K hk hK
    obtain ⟨c,hc0,h⟩ := ext_lower_mass hc hlaw hX hfull hb K hk hK
    refine ⟨c,hc0,?_⟩
    intro A hA ha
    unfold v
    rw [affine_tilt_mass]
    exact h A hA ha
  obtain ⟨V,hV,C,hC,h⟩ := ext_upper_mass hc hlaw ho hX hfull hb hne hi he0
  refine ⟨V,hV,C,hC,?_⟩
  intro A hA ha
  unfold v
  rw [affine_tilt_mass]
  exact h A hA ha
end P21481
