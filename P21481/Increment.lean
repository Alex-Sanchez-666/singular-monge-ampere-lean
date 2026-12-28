import P21481.Dilation
import P21481.Comparison
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def defect (u : E → ℝ) (x : E) := u ((2:ℝ) • x) - 2 * u x

theorem defect_nonneg {D : Set E} {u : E → ℝ} (hc : ConvexOn ℝ D u)
    (h0 : (0:E) ∈ D) (hu : u 0 = 0) {x : E} (hx : (2:ℝ) • x ∈ D) :
    0 ≤ defect u x := by
  have h := hc.2 hx h0 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,smul_zero,add_zero,hu,
    smul_eq_mul,smul_eq_mul] at h
  unfold defect
  linarith

theorem low_defect_image {D : Set E} {u : E → ℝ} {s : Set E} {t : ℝ}
    (hs : ∀ x ∈ s, (2:ℝ) • x ∈ D) :
    slopeImage D u {x | x ∈ s ∧ defect u x ≤ t} ⊆ sectionAt D u t := by
  rintro y ⟨x,⟨hx,hg⟩,hy⟩ z hz
  have h1 := hy _ (hs x hx)
  have h2 := hy z hz
  rw [inner_sub_right, real_inner_smul_right] at h1
  rw [inner_sub_right] at h2
  unfold defect at hg
  linarith

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_integrable (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} (hf : ContinuousOn f (closedBall 0 r)) :
    IntegrableOn f (closedBall 0 r) (singularRadialMeasure μ) := by
  obtain ⟨C,_,hC⟩ := ((isCompact_closedBall (0:E) r).image_of_continuousOn hf).isBounded.exists_pos_norm_le
  refine IntegrableOn.of_bound (by rw [singularRadialMeasure_closedBall μ hr]; finiteness)
    (hf.aestronglyMeasurable measurableSet_closedBall) C ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx using hC _ ⟨x,hx,rfl⟩

noncomputable def radialAverage (μ : Measure E) (u : E → ℝ) (r : ℝ) :=
  (∫ x in closedBall (0:E) r, u x ∂singularRadialMeasure μ) / r^2

theorem defect_integral (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ContinuousOn u (closedBall 0 r))
    (hu2 : ContinuousOn (fun x => u ((2:ℝ) • x)) (closedBall 0 r)) :
    (∫ x in closedBall (0:E) r, defect u x ∂singularRadialMeasure μ) =
      2 * r^2 * (radialAverage μ u (2*r) - radialAverage μ u r) := by
  unfold defect radialAverage
  have hi : IntegrableOn (fun x => 2 * u x) (closedBall 0 r) (singularRadialMeasure μ) :=
    radial_integrable μ hr (continuousOn_const.mul hu)
  rw [integral_sub (radial_integrable μ hr hu2) hi, integral_const_mul, radial_dilate]
  field_simp
end P21481
