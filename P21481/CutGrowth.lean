import P21481.InteriorLocalization
import P21481.MedianCompactImage
import P21481.CutNormalization
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Every sufficiently shallow cut has large normalized mass, uniformly
over affine charts with normalized volume at least one. -/
theorem exposed_cut_growth [Nontrivial E] {v : E → ℝ} {e z p : E} {R : ℝ}
    (hc : ConvexOn ℝ univ v) (hn : ∀ x ∈ univ, 0 ≤ v x)
    (hr : 0 < R) (he : v e = 0) (hzv : v z = 0) (hne : z ≠ e)
    (hl : ∀ a ∈ openSegment ℝ e z, a ∈ ball e R →
      ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ A : Set E, IsOpen A →
        A ⊆ closedBall ((1/2:ℝ) • (e+a)) r →
        c * μ.real A ≤ μ.real (slopeImage univ v A))
    (hex : ExposesAt {x ∈ univ | v x = 0} e p) :
    ∃ δ > 0, ∀ C > (0:ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      let S := {x ∈ closedBall e R | v x - ε * (⟪p,x-e⟫ + δ) < 0}
      IsOpen S ∧ Convex ℝ S ∧ e ∈ S ∧ ∀ (L : E ≃ₗ[ℝ] E) (b : E),
        let A := cutChart L b
        let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
        1 ≤ μ.real (A '' S) →
        C < μ.real (slopeImage (A '' univ) (fun y => t * v (A.symm y)) (A '' S)) := by
  have hD := subset_univ (closedBall e R)
  have hz := mem_univ z
  have hv := (hc.continuousOn isOpen_univ).mono hD
  have heD := hD (mem_closedBall_self hr.le)
  obtain ⟨δ,hδ,hδt⟩ := exposed_tilt (p:=p) hr hv (fun x hx => hn x (hD hx)) he
    (fun x hx => hex x ⟨hD hx.1,hx.2⟩)
  obtain ⟨a,ha,_,hseg,haz,hal,hag⟩ := zero_segment_near_endpoint hc heD hz hn he hzv
    (hex z ⟨hz,hzv⟩ hne) hr hδ
  obtain ⟨r,k,hkr,hk0,hkl⟩ := hl a hseg ha
  have hm := (convex_ball e R) (mem_ball_self hr) ha
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add] at hm
  obtain ⟨c,hc0,htransfer⟩ := transfer_lower μ hr (ball_subset_closedBall hm) hkr hk0 hkl
  let B := (1/32:ℝ) ^ Module.finrank ℝ E * c * (1/2:ℝ) ^ Module.finrank ℝ E
  have hB : 0 < B := by unfold B; positivity
  refine ⟨δ,hδ,?_⟩
  intro C hC
  obtain ⟨N,hN⟩ := exists_nat_gt (C/B)
  have hNp := (div_pos hC hB).trans hN
  obtain ⟨η,hη,hstep⟩ := exposing_step hNp hag
  obtain ⟨ε₀,h₀,ht⟩ := hδt η hη
  refine ⟨ε₀,h₀,?_⟩
  intro ε hε'
  have hε := hε'.1
  let w := fun x => v x - ε * (⟪p,x-e⟫ + δ)
  let S := {x ∈ closedBall e R | w x < 0}
  have hw : ConvexOn ℝ univ w := affine_tilt_convex hc e p ε δ
  have hwc : ContinuousOn w (closedBall e R) :=
    hv.sub (by fun_prop)
  have hH := mul_pos hε hδ
  obtain ⟨hwe,hsph,hwS⟩ := ht ε hε'
  have heS : e ∈ S := ⟨mem_closedBall_self hr.le,hwe.trans_lt (neg_neg_of_pos hH)⟩
  have haS : a ∈ S := by
    refine ⟨ball_subset_closedBall ha,?_⟩
    unfold w
    rw [haz]
    exact sub_neg.mpr (mul_pos hε (by linarith))
  have hsub : S ⊆ closedBall e R := fun _ hx => hx.1
  have hcl := closure_minimal hsub isClosed_closedBall
  have hk := (isCompact_closedBall e R).of_isClosed_subset isClosed_closure hcl
  have hcv : Convex ℝ S := (hw.subset hD (convex_closedBall _ _)).convex_lt 0
  have ho : IsOpen S := tilt_section_open hwc hsph
  have hio : IsOpen (innerCopy e a S) :=
    (ho.smul₀ (by norm_num : (1/2:ℝ) ≠ 0)).preimage (continuous_id.add continuous_const)
  have hpos : 0 < μ.real S := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨e,heS⟩).ne' ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hf : μ (slopeImage univ v S) ≠ ⊤ := by
    have hfin : μ (slopeImage univ v (closure S)) < ⊤ := (compact_entire_slope_image hk hc).measure_lt_top
    apply ne_top_of_le_ne_top hfin.ne
    apply measure_mono
    rintro y ⟨x,hx,hy⟩
    exact ⟨x,subset_closure hx,hy⟩
  let M := μ.real (slopeImage univ v S) / μ.real S
  have hup : μ.real (slopeImage univ v S) ≤ M * μ.real S :=
    (div_mul_cancel₀ _ hpos.ne').symm.le
  have hiS := innerCopy_subset hcv heS haS
  have him : slopeImage univ v (innerCopy e a S) ⊆ slopeImage univ v S := by
    rintro y ⟨x,hx,hy⟩
    exact ⟨x,hiS hx,hy⟩
  have hlo := htransfer _ hio (innerCopy_convex hcv) (hiS.trans hsub)
    (innerCopy_center hcv heS haS)
    ((measure_mono him).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have heq (A : Set E) : μ (slopeImage univ w A) = μ (slopeImage univ v A) :=
    affine_tilt_mass μ univ A v e p ε δ
  have heq' (A : Set E) : μ.real (slopeImage univ w A) = μ.real (slopeImage univ v A) :=
    congrArg ENNReal.toReal (heq A)
  rw [← heq S] at hf
  rw [← heq' S] at hup
  rw [← heq' (innerCopy e a S)] at hlo
  obtain ⟨q,hq,hq'⟩ := hstep _ hH
  have hCM : C < M := ((div_lt_iff₀ hB).mp hN).trans_le (by
    exact section_packing_limit μ hcv (hcl.trans hD) heS haS hk hpos hw (hwc.mono hcl)
      hH hwe (tilt_section_frontier hwc hsph)
      (fun x hx => ⟨(hwS x hx.1 hx.2).2,hx.2.le⟩) hq
      (fun x hx => hq' x (hwS x hx.1 hx.2).1) hf hlo hup)
  refine ⟨ho,hcv,heS,?_⟩
  intro L b A t hvol
  have hL := volumeFactor_pos L
  change 1 ≤ μ.real (cutChart L b '' S) at hvol
  unfold Measure.real at hvol ⊢
  unfold t A
  rw [normalized_cut_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal hL.le]
  rw [cut_chart_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal hL.le] at hvol
  change C < volumeFactor L * μ.real (slopeImage univ v S)
  calc
    C ≤ C * (volumeFactor L * μ.real S) := le_mul_of_one_le_right hC.le hvol
    _ = volumeFactor L * (C * μ.real S) := mul_left_comm _ _ _
    _ < _ := mul_lt_mul_of_pos_left ((lt_div_iff₀ hpos).mp hCM) hL
end P21481
