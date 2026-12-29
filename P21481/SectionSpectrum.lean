import P21481.JohnMass
import P21481.ShortestRate
import P21481.AxisDiameter
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open MeasureTheory
variable {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- The shortest axis obeys the critical upper bound unconditionally,
while the longest axis measures the whole diameter. -/
theorem section_spectrum (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {d : ℕ} [NeZero d] (hd : Module.finrank ℝ E = d) :
    ∃ R A δ : ℝ, 0 < R ∧ closedBall (0:E) R ⊆ D ∧ 0 < A ∧ 0 < δ ∧
    ∀ t ∈ Ioc 0 δ, let K := sectionAt (closedBall (0:E) R) u t
    ∃ (L : E ≃ₗ[ℝ] E) (p : PrincipalFrame L d) (a : E),
      ‖a‖ ≤ d ∧ closedBall a 1 ⊆ L ⁻¹' K ∧ L ⁻¹' K ⊆ closedBall a (d:ℝ) ∧
      2*p.l 0 ≤ diam K ∧ diam K ≤ 2*d*p.l 0 ∧
      ∀ m > (0:ℝ), (∀ i, m ≤ p.l i) → m^(d+1) ≤ A*t := by
  obtain ⟨R,c,C,δ,hr,hD,_,hC,hδ,_,H⟩ := john_mass_and_width ho hc hu hn hma
  let b := μ.real (ball (0:E) (1/2))
  have hb : 0 < b :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' (by finiteness)
  refine ⟨R,3*C/b,δ,hr,hD,by positivity,hδ,?_⟩
  intro t ht
  obtain ⟨L,a,ha,hi,he,hh⟩ := H t ht
  rw [hd] at ha he
  obtain ⟨p⟩ := principal_frame_exists L hd
  have hk := sectionAt_isCompact hr ht.1.le (Subset.refl _) ((hc.continuousOn ho).mono hD)
  obtain ⟨h1,h2⟩ := axis_diameter L p.forward p.pos p.order hk.isBounded hi he
  refine ⟨L,p,a,ha,hi,he,h1,h2,?_⟩
  intro m hm hl
  obtain ⟨T,B,hp,hB,_,_,hmass⟩ := hh 1 one_pos
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr
    (shortest_axis_rate p μ ht.1 (div_pos ht.1 one_pos) hm hl hp hB hC hmass)
end P21481
