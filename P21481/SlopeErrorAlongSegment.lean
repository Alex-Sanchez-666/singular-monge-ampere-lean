import P21481.LinearSlopesOfValue
import P21481.Support
import Mathlib.Analysis.Calculus.Deriv.Slope
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem slope_error_along_segment {u W : E → ℝ} {D : Set E} {C : ℝ}
    (hu : ConvexOn ℝ univ u) (hc : Convex ℝ D)
    (hw : ∀ z ∈ D, DifferentiableAt ℝ W z)
    (hb : ∀ z ∈ D, ∀ p ∈ slopes univ u z, ‖p-gradient W z‖ ≤ C)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    W y - u y ≤ W x - u x + C * ‖y-x‖ := by
  let v := y-x
  let g := fun t : ℝ => x+t • v
  have hg (t : ℝ) : HasDerivAt g v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hm : MapsTo g (Icc (0:ℝ) 1) D := by
    intro t ht
    rw [show g t = (1-t) • x + t • y by unfold g v; module]
    exact hc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let f := fun t => W (g t) - u (g t)
  have hg' : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hf : ContinuousOn f (Icc 0 1) :=
    ((show ContinuousOn W D from fun z hz => (hw z hz).continuousAt.continuousWithinAt).comp
      hg'.continuousOn hm).sub ((continuousOn_univ.mp (hu.continuousOn isOpen_univ)).comp hg').continuousOn
  let M := C * ‖v‖
  have h : f 1 ≤ f 0 + 1 * M := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary hf
      (B := fun t => f 0 + t * M) (B' := fun _ => M) (by simp)
      (by fun_prop) _ _ (right_mem_Icc.mpr zero_le_one)
    · intro t _
      exact (show HasDerivAt (fun s => f 0 + s*M) M t by
        simpa using ((hasDerivAt_id' t).mul_const M).const_add (f 0)).hasDerivWithinAt
    intro t ht r hr
    have hz := hm (Ico_subset_Icc_self ht)
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hu (mem_univ (g t))
    have hd := (hw _ hz).hasFDerivAt.comp_hasDerivAt t (hg t)
    have he : fderiv ℝ W (g t) v - ⟪p,v⟫ ≤ M := by
      rw [← inner_gradient_left,← inner_sub_left]
      apply (real_inner_le_norm _ _).trans
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hb _ hz _ hp) (norm_nonneg _)
    have ht' := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,ht'.eventually
      (gt_mem_nhds (show fderiv ℝ W (g t) v < r + ⟪p,v⟫ by linarith))] with s hs h
    have hs' : 0 < s-t := sub_pos.mpr hs
    have hu' := hp (g s) (mem_univ _)
    rw [show g s - g t = (s-t) • v by unfold g; module,real_inner_smul_right] at hu'
    change slope (W ∘ g) t s < r + ⟪p,v⟫ at h
    rw [slope_def_field,div_lt_iff₀ hs'] at h ⊢
    simp only [f,Function.comp_apply] at h ⊢
    linarith
  simpa [f,g,M,v] using h

end P21481
