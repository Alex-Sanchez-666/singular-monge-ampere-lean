import P21481.ModelHessianBounds
import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem radial_annular_ellipticity (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) :
    let W := modelRadial (E := E) (Module.finrank ℝ E) (μ.real (ball (0:E) 1))
    let H := fderiv ℝ (gradient W)
    ∃ m > (0:ℝ), ∃ R > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x : E, ∀ r > (0:ℝ), (∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) →
    ∀ y ∈ ball x r, ContDiffAt ℝ 2 W y ∧ (H y).toLinearMap.IsSymmetric ∧
      (∀ w, m*‖w‖^2 ≤ ⟪H y w,w⟫) ∧ ‖H y‖ ≤ R ∧
      ∀ z ∈ ball x r, ‖H y - H z‖ ≤ M * Real.sqrt (‖y-z‖/r) := by
  intro W H
  let d := Module.finrank ℝ E
  let ω := μ.real (ball (0:E) 1)
  have hω : 0 < ω := inv_pos.mp (ball_density_pos μ)
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  let f := fun y : E => ((d:ℝ)*ω)⁻¹ * ‖y‖^(1-(d:ℝ))
  obtain ⟨a,ha,_,_,_,_,hlo,_⟩ := annular_density_bounds
    (K := ((d:ℝ)*ω)⁻¹) (p := 1-(d:ℝ)) (by positivity) (by linarith)
  obtain ⟨R,hR,M,hM,h⟩ := model_hessian_bounds (E := E) d ω
  refine ⟨a/R^(d-1),by positivity,R,hR,M*4,by positivity,?_⟩
  intro x r hr hball y hy
  have hn (w : E) (hw : w ∈ ball x r) : w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hball w hw).1.le)
  have hs (w : E) (hw : w ∈ ball x r) : ContDiffAt ℝ 2 W w :=
    (model_smooth_off_zero (hn w hw) d ω).of_le (by simp)
  have hc : ConvexOn ℝ (ball x r) W :=
    (model_radial_sections (E := E) (d := d) (by unfold d; omega) hω).1.subset
      (subset_univ _) (convex_ball _ _)
  have hf : ContinuousAt f y := continuousAt_const.mul
    (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr (hn y hy))))
  have ht := Ioo_subset_Icc_self (hball y hy)
  obtain ⟨hu,hl⟩ := h _ ht
  obtain ⟨_,hsym,hform⟩ := elliptic_of_density μ isOpen_ball hc hs (by
    intro F hF hme
    have hz : (0:E) ∉ F := fun h0 => hn 0 (hF h0) rfl
    exact (model_radial_mass μ (by omega) rfl isOpen_ball hF hme hz).trans
      (withDensity_apply _ hme)) hy hf ha (hlo _ ht).1 hR hu
  refine ⟨hs y hy,hsym,fun w => (hform w).1,hu,?_⟩
  intro z hz
  have hr' : r ≤ ‖x‖ := by
    by_contra! hh
    exact hn 0 (by simpa [mem_ball] using hh) rfl
  have hr2 := hr'.trans (hball x (mem_ball_self hr)).2.le
  have hb : ‖y-z‖ ≤ 4 := by linarith [norm_sub_le y z,(hball y hy).2,(hball z hz).2]
  rw [mul_assoc]
  apply (hl z (Ioo_subset_Icc_self (hball z hz))).trans
  apply mul_le_mul_of_nonneg_left _ hM.le
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖y-z‖),
    mul_le_mul_of_nonneg_left hb (norm_nonneg (y-z)),norm_nonneg (y-z)]

end P21481
