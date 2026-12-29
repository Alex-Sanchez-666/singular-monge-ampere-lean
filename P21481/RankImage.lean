import P21481.MedianFiber
import P21481.FullSupport
import P21481.ExtensionImage
import P21481.InteriorUnique
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem rank_image (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {m : E} (hm : slopes (ball 0 1) u 0 = {m})
    : gradient (dualBall u) '' X =
      {x ∈ ball (0:E) 1 | m ∈ X ∨ x ∉ outerNormals X m} := by
  have hF := (continuous_interior_ranks hc hlaw ho hX hfull hb).2
  have hd := dense_slopes_of_law (gradient_measurable u) (gradient_selection μ hc) hfull
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hx,he⟩ := hF y hy
    refine ⟨hx,or_iff_not_imp_left.mpr ?_⟩
    intro hout hn
    have hs := (dual_pair_iff (y:=y) hc hx).mp (by simp [he])
    rw [normal_singleton hc (fun _ hz => slopes_in_closure hc hd hX hz) hm hx hn,
      mem_singleton_iff] at hs
    exact hout (hs ▸ hy)
  rintro ⟨hx,hx'⟩
  obtain ⟨y,hy⟩ := slopes_nonempty isOpen_ball hc hx
  have hi : y ∈ X := by
    by_contra hn
    obtain ⟨he,hN⟩ := boundary_output hc hlaw ho hX hfull hb rock hm hx hy hn
    exact hx'.elim (fun hi => hn (he.symm ▸ hi)) (fun h => h hN)
  refine ⟨y,hi,?_⟩
  have h := dualBall_slope hc hx hy
  rw [(hF y hi).2,mem_singleton_iff] at h
  exact h.symm
end P21481
