import P21481.SliceDiameterStep
import P21481.SliceAxisLower
import P21481.DyadicDiameterBound
import P21481.ShortCoreRate
import P21481.TransverseAxis
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem bounded_short_slice {d : ℕ} (f : E → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hcomp : ∀ t > (0:ℝ), IsCompact (sectionAt univ f t))
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a)
    (p : ∀ t, PrincipalFrame (L t) d) (k : Fin d)
    (V : Submodule ℝ E) (hv : Module.finrank ℝ V = k.val)
    {c α : ℝ} (hc : 0 < c) (ha : 0 < α)
    (hp : ∀ᶠ t in atTop, closedBall 0 (c * diam (sectionAt univ f t)) ⊆
      V.orthogonalProjectionOnto '' sectionAt univ f t)
    (hcore : ∀ᶠ t : ℝ in atTop, ∀ z : Vᗮ,
      closedBall ((L t).symm z) (t^(-α)) ⊆ L t ⁻¹' sectionAt univ f (2*t) →
        (z:E) ∈ sectionAt univ f t) :
    (∃ C > (0:ℝ), ∀ t > (0:ℝ), diam (sectionAt univ f t ∩ (Vᗮ : Set E)) ≤ C) ∧
    (∃ C > (0:ℝ), ∀ᶠ t : ℝ in atTop, (p t).l k ≤ C) := by
  let r := c/(1+c)
  have hr : 0 < r := by unfold r; positivity
  have hi : ∀ᶠ t : ℝ in atTop, ∃ z : Vᗮ,
      closedBall ((L t).symm z) r ⊆ L t ⁻¹' sectionAt univ f t := by
    filter_upwards [eventually_gt_atTop 0,hp] with t ht hproj
    have hz : (0:E) ∈ sectionAt univ f t := by
      intro z _
      rw [inner_zero_left]
      linarith [hn z]
    exact fixed_slice_inball V (L t) (sectionAt_convex _ _ _) (hcomp _ ht) hz
      (hf _ ht).1 hc hproj
  let D := fun t => diam (sectionAt univ f t ∩ (Vᗮ : Set E))
  have hm : ∀ t > (0:ℝ), ∀ s ≥ t, D t ≤ D s := by
    intro t ht s hs
    exact diam_mono (fun _ hx => ⟨sectionAt_mono hs hx.1,hx.2⟩)
      ((hcomp s (ht.trans_le hs)).isBounded.subset inter_subset_left)
  have hstep : ∀ᶠ t : ℝ in atTop, (1-t^(-α)/r)*D (2*t) ≤ D t := by
    filter_upwards [eventually_gt_atTop 0,hi,hcore,
      (tendsto_rpow_neg_atTop ha).eventually (eventually_lt_nhds hr)] with t ht hball hinner hs
    obtain ⟨z,hz⟩ := hball
    refine slice_diameter_step V (L t) (sectionAt_convex _ _ _) (hcomp _ ht).isBounded
      (sectionAt_mono (show t ≤ 2*t by linarith)) hz
      ⟨by positivity,(div_lt_one hr).mpr hs⟩ ?_
    rwa [div_mul_cancel₀ _ hr.ne']
  obtain ⟨C,hC,hbound⟩ := dyadic_diameter_bound D (fun _ => diam_nonneg) hm hr ha hstep
  refine ⟨⟨C,hC,hbound⟩,C/r,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hi] with t ht hball
  obtain ⟨z,hz⟩ := hball
  rw [le_div_iff₀ hr,mul_comm]
  exact (slice_axis_lower (p t) k V hv (hcomp _ ht).isBounded hr hz).trans (hbound t ht)

end P21481
