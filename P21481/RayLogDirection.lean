import P21481.RayMonoDerivative
import P21481.CurveJet
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e y : E}

theorem rayMono_smooth_at (hb : 0 < ⟪e,y⟫) (l a : ℕ) :
    ContDiffAt ℝ ∞ (rayMono e l a) y := by
  have hi : ContDiffAt ℝ ∞ (fun p => ⟪e,p⟫) y :=
    (innerSL ℝ e).contDiff.contDiffAt
  exact (((contDiff_norm_sq ℝ).contDiffAt).pow l).mul ((hi.inv hb.ne').pow a)

theorem rayLog_direction (hb : 0 < ⟪e,y⟫) (l a : ℕ) (v : E) :
    HasDerivAt (fun t : ℝ => rayLog e l a (y+t • v) v)
      (2*(l:ℝ)*(‖v‖^2/‖y‖^2-2*(⟪y,v⟫/‖y‖^2)^2) + (a:ℝ)*(⟪e,v⟫/⟪e,y⟫)^2) 0 := by
  have hy := ray_ne_zero hb
  have h : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hA := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hB := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 h
  have hC := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 h
  have hu := ((hC.div hA (by simp [hy])).const_mul (2*(l:ℝ))).sub
    (((hasDerivAt_const (0:ℝ) ⟪e,v⟫).div hB (by simp [hb.ne'])).const_mul (a:ℝ))
  convert! hu using 1
  · ext t
    simp [rayLog,Function.comp_def,inner_add_right,real_inner_smul_right,real_inner_comm v y]
    ring
  · simp [real_inner_comm v y,two_smul]
    field_simp
    ring
end P21481
