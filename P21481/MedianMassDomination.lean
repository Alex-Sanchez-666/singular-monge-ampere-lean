import P21481.TangentBounds
import P21481.Comparison
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem tangent_convex_open {D : Set E} (hc : ConvexOn ℝ D u) (ho : IsOpen D)
    (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ (tangentDomain d s D) (tangentScale d s u) ∧ IsOpen (tangentDomain d s D) := by
  refine ⟨⟨?_,?_⟩,ho.preimage (continuous_const.smul continuous_id)⟩
  · intro x hx y hy a b ha hb hab
    change (s^d) • (a • x + b • y) ∈ D
    rw [smul_add,smul_comm (s^d) a,smul_comm (s^d) b]
    exact hc.1 hx hy ha hb hab
  intro x hx y hy a b ha hb hab
  unfold tangentScale
  rw [smul_add,smul_comm (s^d) a,smul_comm (s^d) b,smul_eq_mul,smul_eq_mul,
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (hc.2 hx hy ha hb hab) (by positivity)

theorem tangent_mass_domination [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [Nontrivial E] {D : Set E} (hma : ComparableMA μ D u)
    {d : ℕ} (hd : Module.finrank ℝ E = d) :
    ∃ ν : Measure E, IsLocallyFiniteMeasure ν ∧ ∀ K : Set E, IsCompact K →
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ B ⊆ K, MeasurableSet B →
        μ (slopeImage (tangentDomain d s D) (tangentScale d s u) B) ≤ ν B := by
  obtain ⟨_,C,R,_,_,hr,_,h⟩ := hma
  subst d
  refine ⟨ENNReal.ofReal C • singularRadialMeasure μ,?_,?_⟩
  · constructor
    intro x
    refine ⟨ball (0:E) (‖x‖+1),isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)),?_⟩
    rw [Measure.smul_apply,smul_eq_mul,singularRadialMeasure_ball μ (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  intro K hk
  filter_upwards [self_mem_nhdsWithin,tangent_eventually (show 0 < Module.finrank ℝ E from Module.finrank_pos) hk
    (ball_mem_nhds (0:E) hr)] with s hs hi
  have hs' : 0 < s := hs
  intro B hB hm
  have hsB : (s^Module.finrank ℝ E) • B ⊆ ball (0:E) R := by
    rintro _ ⟨x,hx,rfl⟩
    exact hi x (hB hx)
  have hm' : MeasurableSet ((s^Module.finrank ℝ E) • B) :=
    (Homeomorph.smulOfNeZero _ (by positivity : s^Module.finrank ℝ E ≠ 0)).measurableEmbedding.measurableSet_image.mpr hm
  have hu := (h _ hsB hm').2
  rw [radial_smul μ (by positivity) hm,← tangent_slope_image hs',
    μ.addHaar_smul_of_nonneg hs'.le,mul_left_comm (ENNReal.ofReal C)] at hu
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hu
end P21481
