import P21481.ScaleMeasure
import P21481.Normalize
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

noncomputable def tangentScale (d : ℕ) (r : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  u ((r^d) • x) / (r^d*r)

def tangentDomain (d : ℕ) (r : ℝ) (D : Set E) : Set E :=
  (fun x => (r^d) • x) ⁻¹' D

omit [FiniteDimensional ℝ E] in
theorem tangent_slope_iff {r : ℝ} (hr : 0 < r) {d : ℕ} {x p : E} :
    p ∈ slopes (tangentDomain d r D) (tangentScale d r u) x ↔
      r • p ∈ slopes D u ((r^d) • x) := by
  have H (z : E) : tangentScale d r u x + ⟪p,z-x⟫ ≤ tangentScale d r u z ↔
      u ((r^d) • x) + ⟪r • p,(r^d) • z - (r^d) • x⟫ ≤ u ((r^d) • z) := by
    unfold tangentScale
    rw [div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity),
      ← smul_sub,real_inner_smul_left,real_inner_smul_right]
    ring_nf
  constructor
  · intro h z hz
    let w := (r^d)⁻¹ • z
    have he : (r^d) • w = z := smul_inv_smul₀ (by positivity) _
    have hw : w ∈ tangentDomain d r D := show (r^d) • w ∈ D from he.symm ▸ hz
    simpa only [he] using (H w).mp (h w hw)
  exact fun h z hz => (H z).mpr (h _ hz)

omit [FiniteDimensional ℝ E] in
theorem tangent_slope_image {r : ℝ} (hr : 0 < r) (d : ℕ) (A : Set E) :
    r • slopeImage (tangentDomain d r D) (tangentScale d r u) A =
      slopeImage D u ((r^d) • A) := by
  ext p
  constructor
  · rintro ⟨q,⟨x,hx,hq⟩,rfl⟩
    exact ⟨_,smul_mem_smul_set hx,(tangent_slope_iff hr).mp hq⟩
  rintro ⟨_,⟨x,hx,rfl⟩,hp⟩
  refine ⟨r⁻¹ • p,⟨x,hx,(tangent_slope_iff hr).mpr ?_⟩,smul_inv_smul₀ hr.ne' _⟩
  rwa [smul_inv_smul₀ hr.ne']

theorem tangent_mass_lower [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r m : ℝ} (hr : 0 < r) {A : Set E} (hA : MeasurableSet A)
    (h : ENNReal.ofReal m * singularRadialMeasure μ ((r^Module.finrank ℝ E) • A) ≤
      μ (slopeImage D u ((r^Module.finrank ℝ E) • A))) :
    ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage
      (tangentDomain (Module.finrank ℝ E) r D) (tangentScale (Module.finrank ℝ E) r u) A) := by
  rw [radial_smul μ (by positivity) hA,← tangent_slope_image hr,
    μ.addHaar_smul_of_nonneg hr.le,mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp h
end P21481
