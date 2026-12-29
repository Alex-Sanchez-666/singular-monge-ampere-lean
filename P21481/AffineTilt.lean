import P21481.Restriction
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem affine_tilt_convex {D : Set E} {v : E → ℝ} (hc : ConvexOn ℝ D v)
    (e p : E) (ε δ : ℝ) :
    ConvexOn ℝ D (fun z => v z - ε * (⟪p,z-e⟫ + δ)) := by
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hc.2 hx hy ha hb hab
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,smul_eq_mul] at *
  linarith [congrArg (fun t : ℝ => t * (ε * (⟪p,e⟫ - δ))) hab]

theorem affine_tilt_mass [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (D S : Set E) (v : E → ℝ) (e p : E) (ε δ : ℝ) :
    μ (slopeImage D (fun z => v z - ε * (⟪p,z-e⟫ + δ)) S) =
      μ (slopeImage D v S) := by
  have hs : slopeImage D (fun z => v z - ε * (⟪p,z-e⟫ + δ)) S =
      (fun y => y + ε • p) ⁻¹' slopeImage D v S := by
    ext y
    simp only [slopeImage,Set.mem_ofPred_eq,mem_preimage]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    constructor <;> intro h z hz <;> specialize h z hz <;>
      simp only [inner_sub_right,inner_add_left,real_inner_smul_left] at h ⊢ <;> linarith
  rw [hs,measure_preimage_add_right]

theorem zero_segment_near_endpoint {D : Set E} {v : E → ℝ} {e z p : E} {R δ : ℝ}
    (hc : ConvexOn ℝ D v) (he : e ∈ D) (hz : z ∈ D)
    (hn : ∀ x ∈ D, 0 ≤ v x) (hve : v e = 0) (hvz : v z = 0)
    (hp : ⟪p,z-e⟫ < 0) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ a ∈ ball e R, a ∈ D ∧ a ∈ openSegment ℝ e z ∧ v a = 0 ∧ -δ < ⟪p,a-e⟫ ∧ ⟪p,a-e⟫ < 0 := by
  let f := fun t : ℝ => (1-t) • e + t • z
  have hcont : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 e) := by
    simpa only [f,sub_zero,one_smul,zero_smul,add_zero] using
      (hcont.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), -δ < t * ⟪p,z-e⟫ := by
    have h := (continuous_id.mul (continuous_const (y:=⟪p,z-e⟫))).continuousAt (x:=(0:ℝ))
    exact h.eventually (lt_mem_nhds (by simpa using hδ : -δ < (0:ℝ)*⟪p,z-e⟫))
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ t < 1 ∧ f t ∈ ball e R ∧ -δ < t * ⟪p,z-e⟫ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hR)),
      eventually_nhdsWithin_of_eventually_nhds hsmall] with t ht ht1 hb hl
    exact ⟨ht,ht1,hb,hl⟩
  obtain ⟨t,ht,ht1,hball,hlow⟩ := hev.exists
  have hmem : f t ∈ D := hc.1 he hz (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have hzero : v (f t) = 0 := by
    apply le_antisymm _ (hn _ hmem)
    simpa [f,hve,hvz] using hc.2 he hz (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have heq : f t - e = t • (z-e) := by
    simp only [f,sub_smul,one_smul,smul_sub]
    abel
  refine ⟨f t,hball,hmem,⟨1-t,t,sub_pos.mpr ht1,ht,by ring,rfl⟩,hzero,?_⟩
  rw [heq,real_inner_smul_right]
  exact ⟨hlow,mul_neg_of_pos_of_neg ht hp⟩
end P21481
