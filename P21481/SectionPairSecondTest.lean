import P21481.SectionPairTransport
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem section_symmetric_error {v : E → ℝ} {c d e : ℝ}
    (he : ∀ y ∈ ball (0:E) r, |(u y + c) - (v y + d)| ≤ e)
    (hx : x ∈ ball (0:E) r) :
    |(u x + u (-x) - 2*u 0) - (v x + v (-x) - 2*v 0)| ≤ 4*e := by
  have hx' : -x ∈ ball (0:E) r := by simpa [mem_ball_zero_iff] using hx
  have h0 : (0:E) ∈ ball (0:E) r := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hx))
  obtain ⟨h1,h2⟩ := abs_le.mp (he x hx)
  obtain ⟨h3,h4⟩ := abs_le.mp (he (-x) hx')
  obtain ⟨h5,h6⟩ := abs_le.mp (he 0 h0)
  rw [abs_le]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem section_directional_comparison {v : E → ℝ} {c d e B t α β : ℝ}
    (he : ∀ y ∈ ball (0:E) r, |(u y + c) - (v y + d)| ≤ e)
    (hx : x ∈ ball (0:E) r) (ht : 0 < t)
    (hu : |u x + u (-x) - 2*u 0 - α*t^2| ≤ B*t^3)
    (hv : |v x + v (-x) - 2*v 0 - β*t^2| ≤ B*t^3) :
    |α-β| ≤ 4*e/t^2 + 2*B*t := by
  have h := section_symmetric_error he hx
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
  have hm : |α-β| * t^2 = |(α-β)*t^2| := by rw [abs_mul,abs_of_pos (sq_pos_of_pos ht)]
  rw [hm,add_mul,div_mul_cancel₀ _ (by positivity : t^2 ≠ 0),abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp hu
  obtain ⟨h5,h6⟩ := abs_le.mp hv
  constructor <;> linarith
variable [MeasurableSpace E] (μ : Measure E)

theorem section_pair_second_test {v : E → ℝ} {k l m M e : ℝ}
    (hp : FrozenSectionPair μ x D A u v k h l r m M e) :
    ∃ L : E ≃ₗ[ℝ] E,
      let T := cutChart L (-L x)
      let d := (Module.finrank ℝ E:ℝ)
      let t := volumeFactor L ^ (2/d)
      let U := fun y => t * u (T.symm y)
      let V := fun y => t * v (T.symm y)
      T x = 0 ∧ ball (0:E) r ⊆ T '' A ∧ T '' A ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*d+1) ∧
      m ≤ t*h ∧ t*h ≤ M ∧ FrozenSectionModel μ (T '' D) U k ∧
      FrozenSectionModel μ (T '' A) V k ∧
      ∀ y ∈ ball (0:E) r,
        |(U y + U (-y) - 2*U 0) - (V y + V (-y) - 2*V 0)| ≤ 4*e ∧
        ∀ q B α β : ℝ, 0 < q →
          |U y + U (-y) - 2*U 0 - α*q^2| ≤ B*q^3 →
          |V y + V (-y) - 2*V 0 - β*q^2| ≤ B*q^3 →
          |α-β| ≤ 4*e/q^2 + 2*B*q := by
  obtain ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,he⟩ := hp
  refine ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,?_⟩
  intro y hy
  have hball := fun z (hz : z ∈ ball (0:E) r) => he z (hi hz)
  exact ⟨section_symmetric_error hball hy,fun _ _ _ _ hq =>
    section_directional_comparison hball hy hq⟩
end P21481
