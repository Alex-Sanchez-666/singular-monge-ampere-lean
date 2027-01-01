import P21481.MedianScaledIntegral
import P21481.MedianSlopePreimage
import P21481.MedianCompactImage
import P21481.MedianRates
import P21481.TangentBounds
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_scaled_transport
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (m : E) {d : ℕ} (hd : Module.finrank ℝ E = d) {A : Set E} (hk : IsCompact A) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let B := slopeImage (tangentDomain d s (ball 0 1)) (tangentScale d s (normalized u m)) A
      MeasurableSet B ∧ (∀ y ∈ B, m+s • y ∈ closure X) ∧
      (∫ y in B, p (m+s • y) ∂μ) = (singularRadialMeasure μ).real A := by
  have hd' : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨M,_,hM⟩ := (unitBall_slopeRegion_compact hc hlt).isBounded.exists_pos_norm_le
  have hQ := gradient_measurable u
  have hsel := gradient_selection μ hc
  have hac : (rankLaw μ).map (gradient u) ≪ μ := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [self_mem_nhdsWithin,tangent_eventually hd' hk (ball_mem_nhds (0:E) hhalf)]
    with s hs hsub
  have hs' : 0 < s := hs
  have ha : IsCompact ((s^d) • A) :=
    hk.image (continuous_const.smul continuous_id : Continuous (fun x : E => (s^d) • x))
  have hsmall : (s^d) • A ⊆ ball (0:E) (1/2) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hsub x hx
  have hi := hsmall.trans (ball_subset_ball hlt.le)
  have hB : MeasurableSet (slopeImage (ball 0 1) u ((s^d) • A)) := by
    apply IsCompact.measurableSet
    refine compact_slope_image_of_bound ha ((hc.continuousOn isOpen_ball).mono hi) (M:=M) ?_
    intro x hx' y hy
    exact hM y ⟨x,(mem_ball_zero_iff.mp (hsmall hx')).le,hy⟩
  dsimp only
  rw [median_slope_preimage _ _ _ hs']
  refine ⟨hB.preimage (show Measurable (fun y : E => m+s • y) by fun_prop),?_,?_⟩
  · rintro y ⟨x,hx',hy⟩
    exact slopes_in_closure hc (dense_slopes_of_law hQ hsel hfull) hx (hi hx') hy
  rw [median_scaled_integral hp hn m hs' hB,← hlaw,Measure.real,
    transport_inverse hc hQ hac hsel ha.measurableSet hi,radial_smul μ (by positivity) hk.measurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),hd,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  rfl
end P21481
