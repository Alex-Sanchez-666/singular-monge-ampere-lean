import P21481.ExposedInsideContactCap
import P21481.ConjugateInteriorGrowth
import P21481.Support
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem slope_fiber_closed {F : E → ℝ} (hc : ConvexOn ℝ univ F) (p : E) :
    IsClosed {z | p ∈ slopes univ F z} := by
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have he : {z | p ∈ slopes univ F z} = ⋂ w : E, {z | F z + ⟪p,w-z⟫ ≤ F w} := by
    ext z
    simp [slopes]
  rw [he]
  exact isClosed_iInter fun w => isClosed_le (hf.add (continuous_const.inner
    (continuous_const.sub continuous_id))) continuous_const

omit [FiniteDimensional ℝ E] in
theorem slope_at_equal_support {F : E → ℝ} {p x y : E}
    (hp : p ∈ slopes univ F x) (hy : F y = F x + ⟪p,y-x⟫) :
    p ∈ slopes univ F y := by
  intro z _
  rw [hy,add_assoc,← inner_add_right,show y-x+(z-y) = z-x by abel]
  exact hp z (mem_univ _)

theorem strict_slope_of_localization {O : Set E} {G : E → ℝ}
    (ho : IsOpen O) (hc : ConvexOn ℝ O G) (hf : FiniteConjugate O G)
    {e : E} (he : e ∈ O) (hen : ‖e‖ = 1) (hd : ∀ z ∈ closure O, 0 ≤ ⟪e,z⟫) :
    let F := openConjugate O G
    (slopes univ F 0 = {0}) → slopeImage univ F univ ⊆ closure O →
    (∀ p y : E, p ∈ slopes univ F y → y ≠ 0 → ∀ R > (0:ℝ), ∀ q,
      ExposesAt ({z | p ∈ slopes univ F z} ∩ closedBall y R) y q →
      ∀ z : E, p ∈ slopes univ F z → z = y) →
    ∀ x : E, x ≠ 0 → 0 ≤ ⟪e,x⟫ → ∀ p ∈ slopes univ F x, 0 < ⟪e,p⟫ := by
  intro F h0 hi hl x hx hxe p hp
  by_contra! h
  have hF : ConvexOn ℝ univ F := open_conjugate_convex hf ⟨e,he⟩
  obtain ⟨r,hr,M,hm⟩ := conjugate_interior_growth ho hc hf he
  let Z := {z | p ∈ slopes univ F z}
  have hb (z : E) (hz : z ∈ Z) : ⟪e-p,z⟫ + r*‖z‖ ≤ M + F x - ⟪p,x⟫ := by
    have hh := hz x (mem_univ _)
    rw [inner_sub_right] at hh
    rw [inner_sub_left]
    have hZ : ⟪e,z⟫ + r*‖z‖ - M ≤ F z := hm z
    linarith
  have hz : (0:E) ∈ Z → 0 ≤ ⟪e-p,x⟫ := by
    intro h'
    change p ∈ slopes univ F 0 at h'
    rw [h0,mem_singleton_iff] at h'
    rwa [h',sub_zero]
  obtain ⟨y,hy,hy0,R,hR,q,hq⟩ := exposed_inside_contact_cap
    (slope_fiber_closed hF p) hp hx hz hr hb
  have heq := hl p y hy hy0 R hR q hq
  obtain ⟨w,hw⟩ := slopes_nonempty isOpen_univ hF (mem_univ (x-e))
  have hn := hd w (hi ⟨_,mem_univ _,hw⟩)
  have hw' := hw x (mem_univ _)
  rw [sub_sub_cancel,real_inner_comm] at hw'
  have he' : F (x-e) = F x + ⟪p,x-e-x⟫ := by
    apply le_antisymm _ (hp _ (mem_univ _))
    rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,real_inner_comm e p]
    linarith
  have ht := (heq _ (slope_at_equal_support hp he')).trans (heq x hp).symm
  have hne : e = 0 := sub_eq_self.mp ht
  simp [hne] at hen

end P21481
