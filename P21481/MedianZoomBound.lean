import P21481.QuantileSingleton
import P21481.MedianRates
import P21481.MedianZoom
import P21481.TangentBounds
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]


theorem median_zoom_bound
    {u p : E → ℝ} {X : Set E} (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hx : Convex ℝ X) (hfull : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ X)
    (ho : IsOpen X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C)
    (rock : ContactSum X u) {d : ℕ} [NeZero d] (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    {K : Set E} (hk : IsCompact K) :
    let v := normalized u (gradient u 0)
    let D := ball (0:E) 1
    ∃ M : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ K, x ∈ tangentDomain d s D ∧
      medianZoom d u (s^d) x ∈ slopes (tangentDomain d s D) (tangentScale d s v) x ∧
      ‖medianZoom d u (s^d) x‖ ≤ M := by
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
  obtain ⟨M,_,hM⟩ := tangent_local_bounds hd' isOpen_ball h0 (normalized_convex hc m) hL hs hk
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin,hM] with s hsp h
  have hp : 0 < s := hsp
  intro x hx'
  obtain ⟨hi,_,hbound⟩ := h x hx'
  have hy : medianZoom d u (s^d) x ∈ slopes (tangentDomain d s D) (tangentScale d s v) x := by
    apply (tangent_slope_iff hp).mpr
    apply (slope_normalized_iff D u m _ _).mpr
    have hq := quantile_singleton hc hlaw ho hx hfull hb rock hm
      (show (s^d) • x ∈ ball (0:E) 1 from hi)
    unfold D m medianZoom
    rw [Real.pow_rpow_inv_natCast hp.le hd'.ne',smul_inv_smul₀ hp.ne',sub_add_cancel,hq]
    exact mem_singleton _
  exact ⟨hi,hy,hbound _ hy⟩
end P21481
