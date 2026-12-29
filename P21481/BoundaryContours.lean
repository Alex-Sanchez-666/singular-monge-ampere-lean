import P21481.ContourMapContinuous
import P21481.ContourMapInverseContinuous
import P21481.MedianDualNormal
import P21481.ContourMapImages
import P21481.ContourProperties
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem boundary_contours {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (ho : IsOpen X) (hX : Convex ℝ X)
    (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) (hm : gradient u 0 ∈ frontier X) :
    let C := slopeRegion (slopes (ball 0 1) u)
    let Γ := fun a : ℝ => gradient u '' sphere (0:E) a
    ∃ (e : E) (T : E → E), ‖e‖ = 1 ∧ T (gradient u 0) = 0 ∧
      (∃ H : ↥(insert (gradient u 0) X) ≃ₜ ↥(insert 0 (ball e 1)), ∀ y, (H y : E) = T y) ∧
      ∀ a : ℝ, 0 < a → a < 1 →
        Nonempty (closedBall (0:E) a ≃ₜ C a) ∧ frontier (C a) = Γ a ∧
        T '' C a = closedBall (a • e) a ∧ T '' Γ a = sphere (a • e) a ∧
        ∀ b : ℝ, 0 < b → b < 1 → a ≠ b → Γ a ∩ Γ b = {gradient u 0} := by
  intro C Γ
  obtain ⟨w,n,ha⟩ := normal_collapse_axis ho hX hm
  have h := range_topology hd he hc hlaw ho hX hfull hb rock
  refine ⟨-n,contourMap X u w n,by rw [norm_neg,ha.unit],contourMap_median _ _ _ _,?_,?_⟩
  · obtain ⟨_,_,hcl,hs,_⟩ := median_scale_convex_support hd he hc hlaw hX hfull hb
    have hq : ∀ t ∈ ball (0:E) 1, gradient u t ∈ slopes (ball 0 1) u t := by
      intro t ht
      rw [quantile_singleton hc hlaw ho hX hfull hb rock hs ht]
      exact mem_singleton _
    have hn := median_dual_normal hc hlaw ho hX hfull hb rock hs hcl
    have hd' := (continuous_interior_ranks hc hlaw ho hX hfull hb).2
    have hf := contourMap_continuous h hm ha hc hq hn (fun y hy => (hd' y hy).2)
    have hi := contourMap_bijOn h hm ha
    have hg := contourMap_inverse_continuous h hm ha hq hi.invOn_invFunOn.1
    exact ⟨{
      toFun := fun x => ⟨_,hi.mapsTo x.property⟩
      invFun := fun y => ⟨_,hi.surjOn.mapsTo_invFunOn y.property⟩
      left_inv := fun x => Subtype.ext (hi.invOn_invFunOn.1 x.property)
      right_inv := fun y => Subtype.ext (hi.invOn_invFunOn.2 y.property)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _ },
      fun _ => rfl⟩
  intro a ha' ha''
  obtain ⟨hr,hf,_,hbdy⟩ := quantile_contour_properties hd he hc hlaw ho hX hfull hb rock a ha' ha''
  obtain ⟨h1,h2,h3⟩ := contourMap_images h hm ha ha' ha''
  refine ⟨?_,hf,?_,?_,(hbdy hm).2⟩
  · unfold C
    rwa [hr]
  · unfold C
    rwa [hr,smul_neg]
  rwa [smul_neg]
end P21481
