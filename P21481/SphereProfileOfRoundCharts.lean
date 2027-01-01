import P21481.ChartLocalProfile
import P21481.ChartScaleSequence
import P21481.ChartMovingLimit
import P21481.MovingMaxLimit
import P21481.RealJointLocalLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem sphere_profile_of_round_charts [Nontrivial E] (V : Submodule ℝ E)
    {k : ℕ} (hv : Module.finrank ℝ V = k) (hk : 0 < k)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    (hd : ∀ t > (0:ℝ), 0 < diam (sectionAt univ f t))
    {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hr : ∀ v, (X v : Set E) = V.subtype '' closedBall 0 ((1/2)*v.val^((k:ℝ)+1)⁻¹))
    (hX : ∀ (t : ℕ → ℝ), (∀ i, 0 < t i) → Tendsto t atTop atTop →
      ∃ A : ℕ → C(Ioi (0:ℝ), NonemptyCompacts E),
        (∀ i, PhysicalChart f (t i) (A i)) ∧ Tendsto A atTop (𝓝 X)) :
    TendstoLocallyUniformly (fun R : ℝ => fun x => f (R • x) / sphereMaximum f R)
      (fun x => ‖V.orthogonalProjectionOnto x‖^(1+1/(k:ℝ))) atTop := by
  let p := 1+1/(k:ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  apply (real_joint_local_limit
    (V.orthogonalProjectionOnto.continuous.norm.rpow_const (fun _ => Or.inr hp.le))).mpr
  intro x
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro z hz'
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  let r := fun i => (z (ψ i)).1
  have htop : Tendsto r atTop atTop := tendsto_fst.comp (hz'.comp hψ)
  choose y hy hm using fun n => scaled_sphere_maximizer hf (r n)
  obtain ⟨w,hw,φ,hφ,hw'⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq
    (fun n => mem_sphere_zero_iff_norm.mpr (hy n))
  have hw1 := mem_sphere_zero_iff_norm.mp hw
  let R := r ∘ φ
  have hR : Tendsto R atTop atTop := htop.comp hφ.tendsto_atTop
  let s := (1/2:ℝ)/(‖x‖+2)
  have hs : 0 < s := by unfold s; positivity
  have bound (u : E) (hu : ‖u‖ < ‖x‖+2) : s * ‖u‖ < 1/2 :=
    (mul_lt_mul_of_pos_left hu hs).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨t,ht,ht',he⟩ := chart_scale_sequence hc hn hd (hR.atTop_div_const hs)
  obtain ⟨A,hA,ha⟩ := hX t ht ht'
  obtain ⟨c,hc',hl⟩ := chart_local_profile V hk hc hn hz hr hA ha
  have lim := @chart_moving_limit E _ _ _ f hc hn hz V p c s hs R t ht
    (fun n => hd _ (ht n)) he hl
  have hmax := moving_max_limit V (hv.symm ▸ hk) hf hp (mul_pos hc' (Real.rpow_pos_of_pos hs p))
    hR ht hw1 ((hR.eventually (eventually_gt_atTop 0)).mono fun n h => hm (φ n) h)
    (lim hw' (bound w (by linarith [norm_nonneg x])))
    (fun e he' => lim tendsto_const_nhds (bound e (by linarith [norm_nonneg x])))
  have hx : Tendsto (fun n => (z (ψ (φ n))).2) atTop (𝓝 x) :=
    tendsto_snd.comp ((hz'.comp hψ).comp hφ.tendsto_atTop)
  have hh := (lim hx (bound x (by linarith))).div hmax (by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity : c*s^p ≠ 0)] at hh
  refine ⟨φ,hh.congr' (Eventually.of_forall fun n => ?_)⟩
  exact div_div_div_cancel_right₀ (ht n).ne' (f (R n • (z (ψ (φ n))).2)) (sphereMaximum f (R n))

end P21481
