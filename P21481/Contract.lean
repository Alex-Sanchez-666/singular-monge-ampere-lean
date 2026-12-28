import P21481.Boundary
import P21481.Normalize

open Set Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximizing the dual objective on a compact rank domain gives an inverse slope. -/
theorem exists_inverse_slope {D : Set E} {u : E → ℝ}
    (hD : IsCompact D) (hne : D.Nonempty) (hu : ContinuousOn u D) (w : E) :
    ∃ x ∈ D, w ∈ slopes D u x := by
  obtain ⟨x,hx,hm⟩ := hD.exists_isMaxOn hne
    (((continuous_const.inner continuous_id).continuousOn).sub hu)
  refine ⟨x,hx,?_⟩
  intro z hz
  have hh : ⟪w,z⟫ - u z ≤ ⟪w,x⟫ - u x := hm hz
  rw [inner_sub_right]
  linarith

/-- Contracting a section about the midpoint of a minimum segment places each
inverse rank either on the boundary sphere or in the prescribed thin slab. -/
theorem contracted_section_subset [ProperSpace E] {u : E → ℝ} {z e : E} {t ρ : ℝ}
    (hu : ContinuousOn u (closedBall (0:E) 1)) (hu0 : u 0 = 0)
    (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hp : z + ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0)
    (hm : z - ρ • e ∈ sectionAt (closedBall (0:E) 1) u 0) :
    (fun y : E => (1/2:ℝ) • (y+z)) '' sectionAt (closedBall (0:E) 1) u t ⊆
      boundarySlopes (closedBall (0:E) 1) u t ∪
      slopeImage (closedBall (0:E) 1) u
        {x | ‖x‖ < 1 ∧ |⟪e,x⟫| ≤ 2*t/ρ} := by
  rintro w ⟨y,hy,rfl⟩
  let w : E := (1/2:ℝ) • (y+z)
  have hshiftp : w + (ρ/2) • e ∈ sectionAt (closedBall (0:E) 1) u t :=
    sectionAt_mono (by linarith) (sectionAt_midpoint_shift hy hp)
  have hm' : z + ρ • (-e) ∈ sectionAt (closedBall (0:E) 1) u 0 := by
    simpa [sub_eq_add_neg] using hm
  have hshiftm : w - (ρ/2) • e ∈ sectionAt (closedBall (0:E) 1) u t := by
    simpa [w, sub_eq_add_neg] using
      sectionAt_mono (by linarith : t/2 ≤ t) (sectionAt_midpoint_shift hy hm')
  have hw : w ∈ sectionAt (closedBall (0:E) 1) u t := by
    intro x hx
    have h1 := hshiftp x hx
    have h2 := hshiftm x hx
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1 h2
    linarith
  obtain ⟨x,hx,hs⟩ := exists_inverse_slope (isCompact_closedBall (0:E) 1)
    ⟨0, by simp⟩ hu w
  have hxn : ‖x‖ ≤ 1 := by simpa using hx
  rcases hxn.lt_or_eq with hi | hb
  · right
    refine ⟨x,⟨hi,?_⟩,hs⟩
    exact slab_bound_of_section_shifts hρ (by simp) hu0 hx hs hshiftp hshiftm
  · left
    exact ⟨hw,x,hx,hb,hs⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The midpoint contraction multiplies Haar volume by 2 to the minus dimension. -/
theorem measure_midpoint_image (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E) (z : E) :
    μ ((fun y : E => (1/2:ℝ) • (y+z)) '' S) =
      (2 : ℝ≥0∞)⁻¹ ^ Module.finrank ℝ E * μ S := by
  have hset : (fun y : E => (1/2:ℝ) • (y+z)) '' S =
      (1/2:ℝ) • ((fun y : E => y + -z) ⁻¹' S) := by
    ext w
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_smul_set.mpr ⟨y+z,by simpa using hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y-z,by simpa [sub_eq_add_neg] using hy,by simp⟩
  rw [hset, μ.addHaar_smul, measure_preimage_add_right]
  congr 1
  rw [abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]
  rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem measureReal_midpoint_image (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E) (z : E) :
    μ.real ((fun y : E => (1/2:ℝ) • (y+z)) '' S) =
      (1/2:ℝ) ^ Module.finrank ℝ E * μ.real S := by
  simp only [measureReal_def, measure_midpoint_image, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
end P21481
