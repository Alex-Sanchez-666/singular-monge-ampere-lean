import P21481.HomogeneousFirst
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
open Metric
variable [FiniteDimensional ℝ E]

theorem homogeneous_gradient_bound {f : E → ℝ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → f (r • z) = r^2*f z)
    (hW : IsCompact (closure W)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ W, ∀ v, (lineFirst f z v)^2 ≤ B * ‖v‖^2 := by
  have he : ContinuousOn (fderiv ℝ f) (sphere (0:E) 1) := by
    intro z hz
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    exact ((hs z hn).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:E) 1).bddAbove_image (he.norm.pow 2)
  obtain ⟨R,hR⟩ := hW.bddAbove_image ((continuous_norm : Continuous (fun x : E => ‖x‖)).pow 2).continuousOn
  refine ⟨max 0 R * max 0 M,by positivity,?_⟩
  intro z hz v
  by_cases h : z = 0
  · subst z
    have h0 := homogeneous_first hs hh 0 v (show (0:ℝ) < 2 by norm_num)
    rw [smul_zero] at h0
    rw [show lineFirst f 0 v = 0 by linarith,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let y := ‖z‖⁻¹ • z
  have hy : y ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,show y = ‖z‖⁻¹ • z from rfl,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have h1 : ‖fderiv ℝ f y‖^2 ≤ M := hM (mem_image_of_mem _ hy)
  have h2 : ‖z‖^2 ≤ R := hR (mem_image_of_mem _ (subset_closure hz))
  have h3 : lineFirst f z v = ‖z‖*lineFirst f y v := by
    rw [← homogeneous_first hs hh y v (norm_pos_iff.mpr h)]
    simp [y,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  rw [h3,mul_pow,mul_assoc]
  apply mul_le_mul (h2.trans (le_max_right _ _)) _ (sq_nonneg _) (le_max_left _ _)
  rw [← sq_abs (lineFirst f y v),← Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ f y).le_opNorm v) 2).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) (sq_nonneg _))
end P21481
