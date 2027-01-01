import P21481.CylinderSectionVolume
import P21481.GrowthOfVolumeLoss
import P21481.ProfileLongSubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem sphere_lower_of_cylinder (u : EntirePotential μ) (hu : u.Pinched (1/2))
    (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 0 < k)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective u.f)))
    {C : ℝ} (hC : 0 < C)
    (hd : ∀ᶠ t in atTop, diam (sectionAt univ u.f t)^(k+1) ≤ C*t) :
    ∃ a > (0:ℝ), ∀ᶠ R : ℝ in atTop, a*R^(1+1/(k:ℝ)) ≤ sphereMaximum u.f R := by
  obtain ⟨A,hA,hb⟩ := cylinder_section_volume μ V u.nonneg u.convex hj
  rw [hv] at hb
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let α := (k:ℝ)/(k+1)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and (eventually_gt_atTop 0))
  have hvol (t : ℝ) (ht : T ≤ t) : μ.real (sectionAt univ u.f t) ≤ A*C^α*t^α := by
    obtain ⟨h,hpos⟩ := hT t ht
    have he := Real.rpow_le_rpow (pow_nonneg diam_nonneg _) h ha.le
    rw [Real.mul_rpow hC.le hpos.le,← Real.rpow_natCast_mul diam_nonneg,
      show ((k+1:ℕ):ℝ)*α = (k:ℝ) by unfold α; push_cast; field_simp,
      Real.rpow_natCast] at he
    rw [mul_assoc]
    exact (hb t hpos (u.section_diameter_positive le_rfl hu t hpos)).trans
      (mul_le_mul_of_nonneg_left he hA.le)
  obtain ⟨a,hpos,h⟩ := growth_of_volume_loss u hu (by positivity : 0 < A*C^α)
    (hT T le_rfl).2 ha hvol
  rw [show α⁻¹ = 1+1/(k:ℝ) by unfold α; rw [inv_div]; field_simp] at h
  refine ⟨a,hpos,?_⟩
  filter_upwards [h] with R hr
  obtain ⟨x,hx,hlt⟩ := hr
  exact hlt.le.trans (le_csSup ((isCompact_sphere (0:E) R).bddAbove_image
    ((u.convex.continuousOn isOpen_univ).mono (subset_univ _))) (mem_image_of_mem _ hx))

end P21481
