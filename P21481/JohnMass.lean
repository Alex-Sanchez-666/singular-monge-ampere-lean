import P21481.UniformMass
import P21481.PairedCoordinates
import P21481.AxisLower
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {D : Set E} {u : E → ℝ}


/-- The small-height mass estimate and shortest-axis estimate for a common
truncation radius. The normalization maps are conclusions. -/
theorem john_mass_and_width (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u) :
    let d := (Module.finrank ℝ E : ℝ)
    ∃ R c C δ : ℝ, 0 < R ∧ closedBall (0:E) R ⊆ D ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧
    (∀ W > (0:ℝ), ∃ η > 0, ∀ t ∈ Ioc 0 η, ∀ (L : E ≃ₗ[ℝ] E) (a : E),
      L ⁻¹' sectionAt (closedBall (0:E) R) u t ⊆ closedBall a d →
      ∀ e : E, ‖e‖ = 1 → W*t ≤ ‖LinearMap.adjoint L.toLinearMap e‖) ∧
    ∀ t ∈ Ioc 0 δ, ∃ (L : E ≃ₗ[ℝ] E) (a : E),
    ‖a‖ ≤ d ∧ closedBall a 1 ⊆ L ⁻¹' sectionAt (closedBall (0:E) R) u t ∧
    L ⁻¹' sectionAt (closedBall (0:E) R) u t ⊆ closedBall a d ∧
    ∀ l > (0:ℝ), ∃ T B : E ≃ₗ[ℝ] E,
    (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) ∧ (∀ x : E, B (T x) = (t/l) • x) ∧
    (∀ x : E, B x = l⁻¹ • LinearMap.adjoint L.toLinearMap x) ∧
    let P := ENNReal.ofReal (t/l) * angularMoment μ (B:E →ₗ[ℝ] E)
    ENNReal.ofReal c * (ENNReal.ofReal (1/(2*d+1)) * P) ≤
      ENNReal.ofReal (volumeFactor L) * μ (closedBall (0:E) (2*d)) ∧
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 * P) := by
  intro d
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E))
  obtain ⟨R,c,C,δ,hr,hD,hc0,hC,hδ,hw,H⟩ :=
    uniform_normal_mass_width ho hc hu hn hma (show 0 < 2*d by positivity)
  refine ⟨R,c,C,δ,hr,hD,hc0,hC,hδ,?_,?_⟩
  · intro W hW
    obtain ⟨η,hη,h⟩ := hw (d*W) (by positivity)
    refine ⟨η,hη,?_⟩
    intro t ht L a ha e he
    have hi := axis_lower_bound L ha (h t ht) e he
    rw [mul_assoc] at hi
    exact le_of_mul_le_mul_left hi hd
  intro t ht
  obtain ⟨L,a,ha,hi,he,hb⟩ := section_john hr ht.1 ((hc.continuousOn ho).mono hD)
    (fun z hz => hn z (hD hz))
  refine ⟨L,a,ha,hi,he,?_⟩
  intro l hl
  obtain ⟨T,B,hpair,hBT,hB⟩ := paired_coordinates L ht.1 hl
  exact ⟨T,B,hpair,hBT,hB,H t ht (t/l) (div_pos ht.1 hl) T L B a hpair hBT hi hb⟩
end P21481
