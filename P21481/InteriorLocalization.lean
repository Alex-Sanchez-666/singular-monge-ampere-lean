import P21481.SectionPacking
import P21481.ExposingStep
import P21481.ExposedTilt
import P21481.TiltSection
import P21481.AffineTilt

open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Interior localization by packing translated polar patches. The density
bounds are needed only on open subsets of the chosen ball. -/
theorem no_exposed_interior {D : Set E} {v : E → ℝ} {e z p : E} {R c C : ℝ}
    (hc : ConvexOn ℝ D v) (hn : ∀ x ∈ D, 0 ≤ v x)
    (hr : 0 < R) (hD : closedBall e R ⊆ D) (hv : ContinuousOn v (closedBall e R))
    (he : v e = 0) (hz : z ∈ D) (hzv : v z = 0) (hne : z ≠ e)
    (hc0 : 0 < c) (hC : 0 < C)
    (hma : ∀ A : Set E, IsOpen A → A ⊆ closedBall e R →
      μ (slopeImage D v A) ≠ ⊤ ∧ c * μ.real A ≤ μ.real (slopeImage D v A) ∧
      μ.real (slopeImage D v A) ≤ C * μ.real A) :
    ¬ ExposesAt {x ∈ D | v x = 0} e p := by
  intro hex
  have heD := hD (mem_closedBall_self hr.le)
  obtain ⟨δ,hδ,hδt⟩ := exposed_tilt (p:=p) hr hv (fun x hx => hn x (hD hx)) he
    (fun x hx => hex x ⟨hD hx.1,hx.2⟩)
  obtain ⟨a,ha,_,haz,hal,hag⟩ := zero_segment_near_endpoint hc heD hz hn he hzv
    (hex z ⟨hz,hzv⟩ hne) hr hδ
  let B := (1/32:ℝ) ^ Module.finrank ℝ E * c * (1/2:ℝ) ^ Module.finrank ℝ E
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (C/B)
  have hNp := (div_pos hC hB).trans hN
  obtain ⟨η,hη,hstep⟩ := exposing_step hNp hag
  obtain ⟨ε,hε,ht⟩ := hδt η hη
  let w := fun x => v x - ε * (⟪p,x-e⟫ + δ)
  let S := {x ∈ closedBall e R | w x < 0}
  have hw : ConvexOn ℝ D w := affine_tilt_convex hc e p ε δ
  have hwc : ContinuousOn w (closedBall e R) :=
    hv.sub (by fun_prop)
  have hH := mul_pos hε hδ
  obtain ⟨hwe,hsph,hwS⟩ := ht ε ⟨hε,le_rfl⟩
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
  obtain ⟨hf,_,hup⟩ := hma S ho hsub
  have hlo := (hma _ hio ((innerCopy_subset hcv heS haS).trans hsub)).2.1
  have heq (A : Set E) : μ (slopeImage D w A) = μ (slopeImage D v A) :=
    affine_tilt_mass μ D A v e p ε δ
  have heq' (A : Set E) : μ.real (slopeImage D w A) = μ.real (slopeImage D v A) :=
    congrArg ENNReal.toReal (heq A)
  rw [← heq S] at hf
  rw [← heq' S] at hup
  rw [← heq' (innerCopy e a S)] at hlo
  obtain ⟨q,hq,hq'⟩ := hstep _ hH
  apply ((div_lt_iff₀ hB).mp hN).not_ge
  exact section_packing_limit μ hcv (hcl.trans hD) heS haS hk hpos hw (hwc.mono hcl)
    hH hwe (tilt_section_frontier hwc hsph)
    (fun x hx => ⟨(hwS x hx.1 hx.2).2,hx.2.le⟩) hq
    (fun x hx => hq' x (hwS x hx.1 hx.2).1) hf hlo hup
end P21481
