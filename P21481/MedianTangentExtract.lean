import P21481.MedianCompactVolume
import P21481.MedianMassDomination
import P21481.MedianScaledTransport
import P21481.MedianImageMass
import P21481.TangentPointLimit
import P21481.TangentLimitGeometry
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_tangent_extract
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} {F : Ultrafilter ℝ} (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (hw : MedianWeakStar μ X p (gradient u 0) b id F) :
    let v := normalized u (gradient u 0)
    let D := ball (0:E) 1
    ∃ U : E → ℝ, (∀ z, Tendsto (fun s => tangentScale d s v z) (F : Filter ℝ) (𝓝 (U z))) ∧
      ConvexOn ℝ univ U ∧ (∀ z, 0 ≤ U z) ∧
      (∃ L > (0:ℝ), ∀ z, U z ≤ L*‖z‖^(1+1/(d:ℝ))) ∧
      ∀ A : Set E, IsCompact A →
        Tendsto (fun s => μ.real (slopeImage (tangentDomain d s D) (tangentScale d s v) A))
          (F : Filter ℝ) (𝓝 (μ.real (slopeImage univ U A))) ∧
        (singularRadialMeasure μ).real A = b * μ.real (slopeImage univ U A) := by
  intro v D
  let m := gradient u 0
  obtain ⟨hma,_,_,hm,_⟩ := median_scale_convex_support hd he hc hlaw hx hfull hb
  have hm' : m ∈ slopes D u 0 := by simp [D,hm,m]
  have h0 : (0:E) ∈ D := mem_ball_self one_pos
  have hd' : 0 < d := by omega
  obtain ⟨m',L,_,_,hL,_,_,_,hl,_⟩ := local_regularity μ hd he D u isOpen_ball h0 hc hma
  have heq : m = m' := by
    have h := hl.self_of_nhds.2.2 m hm'
    rw [norm_zero,Real.zero_rpow (by positivity : (1:ℝ)/(d:ℝ) ≠ 0),mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  subst m'
  have hs : ∀ᶠ x in 𝓝 (0:E), ∀ y ∈ slopes D v x, ‖y‖ ≤ L*‖x‖^(1/(d:ℝ)) := by
    filter_upwards [hl] with x h
    intro y hy
    simpa using h.2.2 (y+m) ((slope_normalized_iff D u m x y).mp hy)
  have hcv : ConvexOn ℝ D v := normalized_convex hc m
  have hv : v 0 = 0 := normalized_zero u m
  have hnn := normalized_nonneg hm'
  obtain ⟨U,ht⟩ := tangent_point_limit hd' isOpen_ball h0 hcv hv hnn hL hs hF
  obtain ⟨hU,hpos,_⟩ := tangent_limit_geometry hd' isOpen_ball h0 hcv hv hnn hF ht
  refine ⟨U,ht,hU,hpos,⟨L,hL,?_⟩,?_⟩
  · intro z
    apply le_of_tendsto (ht z)
    apply Eventually.filter_mono hF
    filter_upwards [self_mem_nhdsWithin,tangent_eventually hd' (isCompact_singleton (x:=z)) hl]
      with s hs' h
    have hsp : 0 < s := hs'
    have hi := (h z (mem_singleton _)).2.1
    change v ((s^d) • z) ≤ _ at hi
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ s^d),
      Real.mul_rpow (by positivity) (norm_nonneg _),Real.rpow_add (by positivity : 0 < s^d),
      Real.rpow_one,one_div,Real.pow_rpow_inv_natCast hsp.le hd'.ne'] at hi
    unfold tangentScale
    apply (div_le_iff₀ (by positivity : 0 < s^d*s)).mpr
    exact hi.trans_eq (by rw [one_div]; ring)
  intro A hk
  obtain ⟨ν,hν,hdom⟩ := tangent_mass_domination (comparable_normalized hma m) he
  have hvol : Tendsto (fun s => μ.real (slopeImage (tangentDomain d s D) (tangentScale d s v) A))
      (F : Filter ℝ) (𝓝 (μ.real (slopeImage univ U A))) := by
    apply (ENNReal.tendsto_toReal ((compact_entire_slope_image hk hU).measure_lt_top (μ:=μ)).ne).comp
    refine compact_slope_volume (ν:=ν) (D:=fun s => tangentDomain d s D)
      F hU ht ?_ ?_ (fun K hK => (hdom K hK).filter_mono hF) hk
    · apply Eventually.filter_mono hF
      filter_upwards [self_mem_nhdsWithin] with s hsp
      exact tangent_convex_open hcv isOpen_ball d hsp
    intro K hK
    obtain ⟨M,_,hM⟩ := tangent_local_bounds hd' isOpen_ball h0 hcv hL hs hK
    exact ⟨M,hM.filter_mono hF⟩
  refine ⟨hvol,?_⟩
  obtain ⟨M,_,hM⟩ := tangent_local_bounds hd' isOpen_ball h0 hcv hL hs hk
  have htr := (median_scaled_transport hc hlaw hx hfull hp hn m he hk).filter_mono hF
  refine median_image_mass ho hx hp hz hb F (show Tendsto id (F : Filter ℝ) (𝓝[>] 0) from hF)
    hw ht ?_ hk (hM.filter_mono hF) (compact_entire_slope_image hk hU)
    (htr.mono fun _ h => ⟨h.1,h.2.1⟩) hvol (htr.mono fun _ h => h.2.2)
  intro z
  exact ((tangent_eventually hd' (isCompact_singleton (x:=z)) (isOpen_ball.mem_nhds h0)).mono
    (fun _ h => h z (mem_singleton _))).filter_mono hF
end P21481
