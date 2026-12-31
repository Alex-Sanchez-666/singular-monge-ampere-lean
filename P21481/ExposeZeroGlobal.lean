import P21481.StrictSlopeOfLocalization
import P21481.AffineTilt
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
theorem expose_zero_global {v : E → ℝ} {e p : E} {R : ℝ}
    (hc : ConvexOn ℝ univ v) (hn : ∀ x ∈ (univ : Set E), 0 ≤ v x)
    (he : v e = 0) (hR : 0 < R)
    (hex : ExposesAt ({x | v x = 0} ∩ closedBall e R) e p) :
    ExposesAt {x | v x = 0} e p := by
  intro z hz hne
  change v z = 0 at hz
  let f := fun t : ℝ => (1-t) • e + t • z
  have hcont : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 e) := by
    simpa only [f,sub_zero,one_smul,zero_smul,add_zero] using
      (hcont.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ f t ∈ ball e R := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))] with t ht ht1 hb
    exact ⟨ht,ht1,hb⟩
  obtain ⟨t,ht,ht1,hball⟩ := hev.exists
  have hzero : v (f t) = 0 := by
    apply le_antisymm _ (hn _ (mem_univ _))
    simpa [f,he,hz] using hc.2 (mem_univ e) (mem_univ z) (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have heq : f t - e = t • (z-e) := by
    simp only [f,sub_smul,one_smul,smul_sub]
    abel
  have hft : f t ≠ e := sub_ne_zero.mp (heq.symm ▸ smul_ne_zero ht.ne' (sub_ne_zero.mpr hne))
  have hi := hex _ ⟨hzero,ball_subset_closedBall hball⟩ hft
  rw [heq,real_inner_smul_right] at hi
  exact neg_of_mul_neg_right hi ht.le

omit [FiniteDimensional ℝ E] in
theorem tilt_slope_shift (F : E → ℝ) (e p q : E) (ε δ : ℝ) (A : Set E) (u : E) :
    u ∈ slopeImage univ (fun x => F x - 1 * (⟪p,x-e⟫ + F e) -
      ε * (⟪q,x-e⟫ + δ)) A ↔ (p + ε • q) + u ∈ slopeImage univ F A := by
  simp only [slopeImage,Set.mem_ofPred_eq]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor <;> intro h z hz <;> specialize h z hz <;>
    simp only [inner_sub_right,inner_add_left,real_inner_smul_left] at h ⊢ <;> linarith

end P21481
