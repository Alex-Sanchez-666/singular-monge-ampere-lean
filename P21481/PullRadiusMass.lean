import P21481.ScalePotential
import P21481.RoundCrossingsEqual
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


noncomputable def pullRadius (t : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  (t⁻¹)^((Module.finrank ℝ E:ℝ)⁻¹) * rescaled v t x

omit [FiniteDimensional ℝ E] in
theorem rescaled_domain_slopes (t : ℝ) (ht : 0 < t) (D A : Set E) (v : E → ℝ) :
    slopeImage ((fun x => t • x) ⁻¹' D) (rescaled v t) A =
      slopeImage D v (t • A) := by
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    refine ⟨t • x,smul_mem_smul_set hx,?_⟩
    intro y hy
    have hy' : t⁻¹ • y ∈ (fun x => t • x) ⁻¹' D := by
      rwa [mem_preimage,smul_inv_smul₀ ht.ne']
    have h := (rescaled_slope_inequality v ht x _ p).mp (hp _ hy')
    rwa [smul_inv_smul₀ ht.ne'] at h
  rintro ⟨_,⟨x,hx,rfl⟩,hp⟩
  exact ⟨x,hx,fun y hy => (rescaled_slope_inequality v ht x y p).mpr (hp _ hy)⟩

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem pull_radius_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    {t : ℝ} (ht : 0 < t) {D : Set E} {v : E → ℝ}
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D v A) = singularRadialMeasure μ A) :
    ∀ A ⊆ (fun x => t • x) ⁻¹' D, MeasurableSet A →
      μ (slopeImage ((fun x => t • x) ⁻¹' D) (pullRadius t v) A) = singularRadialMeasure μ A := by
  intro A ha hA
  have hi : t • A ⊆ D := image_subset_iff.mpr ha
  have hs : MeasurableSet (t • A) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding.measurableSet_image.mpr hA
  have hp : 0 < (t⁻¹)^((Module.finrank ℝ E:ℝ)⁻¹) := by positivity
  unfold pullRadius
  rw [slope_image_height_mul _ _ _ hp,μ.addHaar_smul_of_nonneg hp.le,
    rescaled_domain_slopes t ht,hm _ hi hs,radial_smul μ ht hA,
    Real.rpow_inv_natCast_pow (by positivity) Module.finrank_pos.ne',
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ ht.ne',
    ENNReal.ofReal_one,one_mul]

end P21481
