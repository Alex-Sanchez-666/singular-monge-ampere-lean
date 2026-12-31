import P21481.WeightedPatchPacking
import P21481.RadialPackingLimit
import P21481.ExposeZeroGlobal
import P21481.InteriorLocalization
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal Pointwise

theorem weighted_localization (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α) (hm : Measurable w)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞)
    {F : E → ℝ} (hF : ConvexOn ℝ univ F) (hi : slopeImage univ F univ ⊆ closure O)
    (hmass : ∀ A, MeasurableSet A → (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) =
        d * singularRadialMeasure μ A)
    (p e : E) (hp : p ∈ slopes univ F e) (he0 : e ≠ 0) (R : ℝ) (hR : 0 < R) (q : E)
    (hex : ExposesAt ({z | p ∈ slopes univ F z} ∩ closedBall e R) e q)
    (z : E) (hz : p ∈ slopes univ F z) : z = e := by
  by_contra hne
  let : Nontrivial E := ⟨e,0,he0⟩
  let v := fun x => F x - 1 * (⟪p,x-e⟫ + F e)
  have hv := affine_tilt_convex hF e p 1 (F e)
  have hn (x : E) (hx : x ∈ (univ : Set E)) : 0 ≤ v x := by
    unfold v
    linarith [hp x hx]
  have he : v e = 0 := by simp [v]
  have hzv : v z = 0 := by
    apply le_antisymm _ (hn _ (mem_univ _))
    have hh := hz e (mem_univ _)
    unfold v
    rw [inner_sub_right] at hh ⊢
    linarith
  have hg : ExposesAt {x | v x = 0} e q := by
    apply expose_zero_global hv hn he hR
    intro x hx
    have hh : v x = 0 := hx.1
    unfold v at hh
    exact hex x ⟨slope_at_equal_support hp (by linarith),hx.2⟩
  obtain ⟨r,c,C,hr,hc0,hC,hrad⟩ := radial_local_bounds μ he0
  have hvc : ContinuousOn v (closedBall e r) :=
    (continuousOn_univ.mp (hv.continuousOn isOpen_univ)).continuousOn
  obtain ⟨δ,hδ,hδt⟩ := exposed_tilt (p:=q) hr hvc (fun x _ => hn x (mem_univ _)) he
    (fun x hx => hg x hx.2)
  obtain ⟨a,hball,_,_,haz,hal,hag⟩ := zero_segment_near_endpoint hv (mem_univ e)
    (mem_univ z) hn he hzv (hg z hzv hne) hr hδ
  let b := (1/64:ℝ)^α⁻¹
  let B := ((1/32:ℝ)^Module.finrank ℝ E)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hB : 0 < B := by unfold B; positivity
  have hden : 0 < b * c * (1/2:ℝ)^Module.finrank ℝ E := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B*C/(b*c*(1/2:ℝ)^Module.finrank ℝ E))
  obtain ⟨η,hη,hstep⟩ := exposing_step ((div_pos (mul_pos hB hC) hden).trans hN) hag
  obtain ⟨ε,hε,ht⟩ := hδt η hη
  let g := fun x => v x - ε * (⟪q,x-e⟫ + δ)
  let S := {x ∈ closedBall e r | g x < 0}
  have hgc : ConvexOn ℝ univ g := affine_tilt_convex hv e q ε δ
  have hcont : ContinuousOn g (closedBall e r) := hvc.sub (by fun_prop)
  have hH := mul_pos hε hδ
  obtain ⟨hge,hsph,hgS⟩ := ht ε ⟨hε,le_rfl⟩
  have heS : e ∈ S := ⟨mem_closedBall_self hr.le,hge.trans_lt (neg_neg_of_pos hH)⟩
  have haS : a ∈ S := by
    refine ⟨ball_subset_closedBall hball,?_⟩
    unfold g
    change v a = 0 at haz
    rw [haz]
    exact sub_neg.mpr (mul_pos hε (by linarith))
  have hsub : S ⊆ closedBall e r := fun _ hx => hx.1
  have hcl := closure_minimal hsub isClosed_closedBall
  have hk := (isCompact_closedBall e r).of_isClosed_subset isClosed_closure hcl
  have hcv : Convex ℝ S := (hgc.subset (subset_univ _) (convex_closedBall _ _)).convex_lt 0
  have hop : IsOpen S := tilt_section_open hcont hsph
  have hio : IsOpen (innerCopy e a S) :=
    (hop.smul₀ (by norm_num : (1/2:ℝ) ≠ 0)).preimage (continuous_id.add continuous_const)
  have ht' := ((measure_mono (μ:=μ) hsub).trans_lt measure_closedBall_lt_top).ne
  have hpos : 0 < μ.real S := ENNReal.toReal_pos (hop.measure_pos μ ⟨e,heS⟩).ne' ht'
  have hlow := (hrad _ hio.measurableSet ((innerCopy_subset hcv heS haS).trans hsub)).1
  have hu := (hrad _ hop.measurableSet hsub).2
  obtain ⟨u,huv,hu'⟩ := hstep _ hH
  apply ((div_lt_iff₀ hden).mp hN).not_ge
  apply radial_packing_limit μ hd hd' hc0 hC hb hB hpos ht' hlow hu
  rw [← hmass _ hio.measurableSet,← hmass _ hop.measurableSet]
  have hpol := polar_subset_slopes hgc (subset_univ _) hk (hcont.mono hcl) heS hge hH
    (tilt_section_frontier hcont hsph)
  have hinner := innerCopy_slopes hcv (subset_univ _) heS haS
    (w:=g) (H:=ε*δ) (fun x hx => ⟨(hgS x hx.1 hx.2).2,hx.2.le⟩)
  apply weighted_patch_packing μ ho hc hs ha hm hw hf (m:=p+ε • q) N hH huv
    (fun x (hx : x ∈ S) => hu' x (hgS x hx.1 hx.2).1)
  · rintro y ⟨x,_,hy⟩
    exact hi ⟨x,mem_univ _,hy⟩
  · intro y hy
    exact (tilt_slope_shift F e p q ε δ S y).mp (hpol hy)
  intro y hy
  apply hinner
  refine ⟨y-(p+ε • q),?_,rfl⟩
  apply (tilt_slope_shift F e p q ε δ _ _).mpr
  rwa [add_sub_cancel]

end P21481
