import P21481.PlaneGreenNormalized
import P21481.PlaneKernelUniform
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


theorem plane_joint_conv (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hk : ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      ContinuousAt (Function.uncurry k) (a,x))
    (hg : ∀ a : ℝ, 0 < a → ContinuousAt g a)
    (hb : ∀ a : ℝ, 0 < a → ∀ x, ‖k a x‖ ≤ g a)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => ∫ q, k z.1 (z.2-q) * planeK (r^2) q) (a,p) := by
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,p), 0 < z.1 :=
    continuousAt_fst.eventually (lt_mem_nhds ha)
  have hlim : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,p), g z.1 < g a + 1 :=
    ((hg a ha).comp continuousAt_fst).eventually (gt_mem_nhds (lt_add_one _))
  apply continuousAt_of_dominated (bound := fun q => (g a+1)*planeK (r^2) q)
  · filter_upwards [hpos] with z hz
    have h : Continuous (k z.1) := continuous_iff_continuousAt.mpr fun x =>
      (hk _ hz x).comp (continuousAt_const.prodMk continuousAt_id)
    exact ((h.comp (continuous_const.sub continuous_id')).mul
      (continuous_iff_continuousAt.mpr fun q => (planeK_dp (pow_pos hr 2) q).continuousAt)).aestronglyMeasurable
  · filter_upwards [hpos,hlim] with z hz hl
    apply Eventually.of_forall
    intro q
    rw [norm_mul,Real.norm_eq_abs (planeK _ _),abs_of_pos (planeK_pos (pow_pos hr 2) q)]
    exact mul_le_mul_of_nonneg_right ((hb _ hz _).trans hl.le) (planeK_pos (pow_pos hr 2) q).le
  · exact (planeK_integrable (pow_pos hr 2)).const_mul _
  apply Eventually.of_forall
  intro q
  exact ((hk _ ha (p-q)).comp (f := fun z : ℝ × ℝ => (z.1,z.2-q)) (x := (a,p)) (continuousAt_fst.prodMk
    (continuousAt_snd.sub continuousAt_const))).mul continuousAt_const

end
end P21481
