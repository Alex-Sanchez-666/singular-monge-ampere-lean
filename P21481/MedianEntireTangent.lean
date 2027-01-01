import P21481.MedianBorelMass
import P21481.MedianTangentExtract
import P21481.EntirePotential
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_entire_tangent
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (hp : AEMeasurable p μ) (hn : ∀ᵐ y ∂μ, 0 ≤ p y)
    (ho : IsOpen X) (hz : ∀ y ∉ X, p y = 0)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {b : ℝ} (hb' : 0 < b) {F : Ultrafilter ℝ} (hF : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (hw : MedianWeakStar μ X p (gradient u 0) b id F) :
    ∃ U : EntirePotential μ,
      (∀ z, Tendsto (fun s => tangentScale d s (normalized u (gradient u 0)) z)
        (F : Filter ℝ) (𝓝 (U.f z))) ∧
      (∃ L > (0:ℝ), ∀ z, U.f z ≤ L*‖z‖^(1+1/(d:ℝ))) ∧
      U.ν = ENNReal.ofReal b⁻¹ • singularRadialMeasure μ := by
  obtain ⟨f,ht,hc',hpos,⟨L,hL,hg⟩,hm⟩ :=
    median_tangent_extract hc hlaw hx hfull hp hn ho hz hb hd he hF hw
  have hzero : f 0 = 0 := by
    have h := hg 0
    rw [norm_zero,Real.zero_rpow (by positivity : 1+1/(d:ℝ) ≠ 0),mul_zero] at h
    exact le_antisymm h (hpos 0)
  let ν := ENNReal.ofReal b⁻¹ • singularRadialMeasure μ
  have hν : IsLocallyFiniteMeasure ν := by
    constructor
    intro x
    refine ⟨ball (0:E) (‖x‖+1),isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)),?_⟩
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,singularRadialMeasure_ball μ (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hmass (A : Set E) (ha : IsCompact A) : ν A = μ (slopeImage univ f A) := by
    apply (ENNReal.toReal_eq_toReal_iff' ha.measure_lt_top.ne
      (compact_entire_slope_image ha hc').measure_lt_top.ne).mp
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    change b⁻¹ * (singularRadialMeasure μ).real A = μ.real (slopeImage univ f A)
    rw [(hm A ha).2,inv_mul_cancel_left₀ hb'.ne']
  exact ⟨⟨f,ν,hc',hpos,hzero,fun _ ha => slope_mass_from_compacts hmass ha⟩,ht,⟨L,hL,hg⟩,rfl⟩
end P21481
