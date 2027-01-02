import P21481.OriginalRayData
import P21481.ModifiedMass
import P21481.CutGrowth
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ray_continuation [Nontrivial E] {e : E} {a : ℕ}
    (ha : 0 < a) (hd : Module.finrank ℝ E = a+3) (he : ‖e‖ = 1)
    (rock : ContactSum (rayDomain e a) (supportConjugate (rayDomain e a) (rayH e a))) :
    let X := rayDomain e a
    let u := supportConjugate X (rayH e a)
    let g := extQuantile X u
    let v := g + exteriorPenalty
    extDomain X u = univ ∧ {x | g x = 0} = missingRay e ∧
    μ (slopeImage univ g (ball (0:E) 1)ᶜ) = 0 ∧
    EqOn v g (closedBall (0:E) 1) ∧
    {x | v x = 0} = missingRay e ∩ closedBall (0:E) 1 ∧
    (∀ x : E, 1 < ‖x‖ → ∀ r > (0:ℝ), 0 < μ (slopeImage univ v (ball x r))) ∧
    ∀ R > (0:ℝ), ∃ δ > 0, ∀ C > (0:ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      let S := {x ∈ closedBall (-e) R | v x - ε * (⟪-e,x-(-e)⟫ + δ) < 0}
      IsOpen S ∧ Convex ℝ S ∧ -e ∈ S ∧ ∀ (L : E ≃ₗ[ℝ] E) (b : E),
        let A := cutChart L b
        let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
        1 ≤ μ.real (A '' S) →
        C < μ.real (slopeImage (A '' univ) (fun y => t * v (A.symm y)) (A '' S)) := by
  intro X u g v
  obtain ⟨hD,hg,hn,hZ,ho,hl⟩ := original_ray_data μ ha hd he rock
  have hc : ConvexOn ℝ univ v := hg.add penalty_convex
  have hpen (x : E) : 0 ≤ exteriorPenalty x := by unfold exteriorPenalty; positivity
  have hv (x : E) : 0 ≤ v x := add_nonneg (hn x) (hpen x)
  have hz : {x | v x = 0} = missingRay e ∩ closedBall (0:E) 1 := by
    rw [← hZ]
    ext x
    change g x + exteriorPenalty x = 0 ↔ g x = 0 ∧ x ∈ closedBall (0:E) 1
    rw [mem_closedBall,dist_zero_right,← penalty_zero]
    constructor
    · intro h
      constructor <;> linarith [hn x,hpen x]
    · rintro ⟨h,k⟩
      rw [h,k,add_zero]
  refine ⟨hD,hZ,ho,?_,hz,fun x hx _ hr => modified_exterior_mass μ hg hx hr,?_⟩
  · intro x hx
    change g x + exteriorPenalty x = g x
    rw [(penalty_zero x).mpr (by simpa using hx),add_zero]
  intro R hr
  have he' : ‖-e‖ = 1 := by rw [norm_neg,he]
  have hE : -e ∈ closedBall (0:E) 1 := by rw [mem_closedBall,dist_zero_right,he']
  have hve : v (-e) = 0 := show -e ∈ {x | v x = 0} from by
    rw [hz]; exact ⟨⟨-1,by norm_num,by simp⟩,hE⟩
  have hv0 : v 0 = 0 := show (0:E) ∈ {x | v x = 0} from by
    rw [hz]; exact ⟨⟨0,le_rfl,by simp⟩,mem_closedBall_self zero_le_one⟩
  refine exposed_cut_growth μ hc (fun x _ => hv x) hr hve hv0
    (Ne.symm (norm_ne_zero_iff.mp (by rw [he']; exact one_ne_zero))) ?_ ?_
  · intro y hy _
    have hcl : -e ∈ closure (ball (0:E) 1) := by rw [closure_ball _ one_ne_zero]; exact hE
    have hU := convex_ball (0:E) (1:ℝ)
    have hi := hU.openSegment_closure_interior_subset_interior hcl
      (show (0:E) ∈ interior (ball (0:E) 1) by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos) hy
    have hm : (1/2:ℝ) • (-e+y) ∈ interior (ball (0:E) 1) :=
      hU.openSegment_closure_interior_subset_interior hcl hi
        ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,(smul_add _ _ _).symm⟩
    obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hm)
    obtain ⟨c,hc0,hlo⟩ := hl _ (isCompact_closedBall _ _) hs
    refine ⟨r,c,hr',hc0,?_⟩
    intro A hA hsub
    have hf : μ (slopeImage univ v A) ≠ ⊤ := by
      have hfin : μ (slopeImage univ v (closedBall ((1/2:ℝ) • (-e+y)) r)) < ⊤ :=
        (compact_entire_slope_image (isCompact_closedBall _ _) hc).measure_lt_top
      apply ne_top_of_le_ne_top hfin.ne
      apply measure_mono
      rintro p ⟨x,hx,hp⟩
      exact ⟨x,hsub hx,hp⟩
    have hle : ENNReal.ofReal c * μ A ≤ μ (slopeImage univ v A) := by
      apply (hlo A hA hsub).trans
      apply measure_mono
      rintro p ⟨x,hx,hp⟩
      refine ⟨x,hx,fun z hzz => ?_⟩
      change g x + exteriorPenalty x + _ ≤ g z + exteriorPenalty z
      rw [(penalty_zero x).mpr (mem_ball_zero_iff.mp (hs (hsub hx))).le,add_zero]
      exact (hp z hzz).trans (le_add_of_nonneg_right (hpen z))
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0.le]
      using ENNReal.toReal_mono hf hle
  · intro x hx hne
    have hx' : x ∈ {x | v x = 0} := hx.2
    rw [hz] at hx'
    have hnx : ‖x‖ ≤ 1 := by simpa using hx'.2
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real,he',real_inner_comm (-e) x] at hpos
    rw [inner_sub_right,real_inner_self_eq_norm_sq,he']
    nlinarith [norm_nonneg x]
end P21481
