import P21481.PlaneWindowCover
import P21481.PlaneWindowDecay
import P21481.PlaneWindowSum
import P21481.PlanePhiJoint1
open MeasureTheory Set Filter
namespace P21481

theorem plane_window_weighted {c y P D : ℝ} (hc : 0 < c) (hy : 0 < y) (hp : 0 < P)
    (hs : Real.sqrt (4*c*y) ≤ P) (hd : 0 ≤ D) {g : ℝ → ℝ} (hg : Continuous g)
    (hw : ∀ t : ℝ, 1 ≤ t → (∫ p in Icc (-(t*P)) (t*P), |g p|) ≤ D*t^2) :
    let f := fun p => deriv (fun x => planePhi c P x y) p * g p
    Integrable f ∧ (∫ p, ‖f p‖) ≤ 155904*D/P^2 := by
  intro f
  have hf : Continuous f := by
    apply Continuous.mul _ hg
    exact continuous_iff_continuousAt.mpr fun p =>
      (plane_phi_joint1 hc hy hp p).comp (continuousAt_const.prodMk continuousAt_id)
  have hsub (t : ℝ) : planeWindowBand P t ⊆ Icc (-(t*P)) (t*P) :=
    fun _ h => abs_le.mp h.1
  have hm (t : ℝ) : MeasurableSet (planeWindowBand P t) := by
    unfold planeWindowBand
    exact (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul (measurable_const.add continuous_abs.measurable)))
  rw [show 155904*D/P^2 = 2*(77952*D/P^2) by ring]
  refine plane_window_sum (fun n => hm (2^n)) (plane_window_cover hp)
    (fun n => (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hsub _)) ?_
  intro n
  let t : ℝ := 2^n
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let B := 77952/(t^4*P^2)
  have hb : 0 ≤ B := by unfold B; positivity
  have hi : IntegrableOn (fun p => B*|g p|) (Icc (-(t*P)) (t*P)) :=
    (continuous_const.mul hg.abs).continuousOn.integrableOn_compact isCompact_Icc
  have hi' : IntegrableOn f (planeWindowBand P t) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hsub _)
  apply le_trans (integral_mono_ae hi'.norm (hi.mono_set (hsub t)) ?_)
  · apply le_trans (setIntegral_mono_set hi (Eventually.of_forall fun _ =>
      mul_nonneg hb (abs_nonneg _)) (Eventually.of_forall fun _ h => hsub t h))
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hw t ht) hb).trans
    change B*(D*t^2) ≤ 77952*D/P^2/t
    unfold B
    field_simp
    nlinarith
  filter_upwards [ae_restrict_mem (hm t)] with p h
  change ‖deriv (fun x => planePhi c P x y) p * g p‖ ≤ B*|g p|
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (plane_window_decay hc hy hp ht' hs h.2) (abs_nonneg _)
end P21481
