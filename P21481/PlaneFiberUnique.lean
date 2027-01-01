import P21481.PlaneOriginRigidity
import P21481.PlaneCoercive
import P21481.PlaneLocalization
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem plane_fiber_unique (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) (hc : ConvexOn ℝ univ f)
    (h0 : f 0 = 0) (hn : ∀ z, 0 ≤ f z) {d : ℝ} (hd' : 0 < d)
    (hm : ∀ A, MeasurableSet A → μ (slopeImage univ f A) =
      ENNReal.ofReal d * singularRadialMeasure μ A)
    {p x z : E} (hx : p ∈ slopes univ f x) (hz : p ∈ slopes univ f z) : z = x := by
  have hma : ComparableMA μ univ f := by
    refine ⟨d,d,1,hd',le_rfl,one_pos,subset_univ _,?_⟩
    intro A _ hA
    rw [hm A hA]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨hpos,hs⟩ := plane_origin_rigidity μ hd hc h0 hn hma
  have hzero (hp : p ∈ slopes univ f 0) (w : E) (hw : p ∈ slopes univ f w) : w = 0 := by
    rw [hs,mem_singleton_iff] at hp
    have h := hw 0 (mem_univ _)
    rw [hp,inner_zero_left,add_zero,h0] at h
    exact Classical.byContradiction fun hne => (hpos w hne).not_ge h
  by_cases h : x = 0
  · subst x
    exact hzero hx z hz
  obtain ⟨r,hr,hb⟩ := plane_coercive hc h0 hn hpos
  let Z := {w | p ∈ slopes univ f w}
  have hZ (w : E) (hw : w ∈ Z) : ⟪-p,w⟫ + r*‖w‖ ≤ f x - ⟪p,x⟫ + r := by
    have h1 := hw x (mem_univ _)
    rw [inner_sub_right] at h1
    rw [inner_neg_left]
    linarith only [h1,hb w]
  have hne : (0:E) ∈ Z → 0 ≤ ⟪-p,x⟫ := fun hp => (h (hzero hp x hx)).elim
  obtain ⟨y,hy,hy0,R,hR,q,hq⟩ := exposed_inside_contact_cap
    (slope_fiber_closed hc p) hx h hne hr hZ
  have hu := plane_localization μ hc hd' hm p y hy hy0 R hR q hq
  exact (hu z hz).trans (hu x hx).symm

end
end P21481
