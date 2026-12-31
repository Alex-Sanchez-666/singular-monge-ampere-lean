import P21481.RadialOpen
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem projected_open_mass (Q : E →L[ℝ] E) {a : ℝ} (ha : 0 < a)
    {U : Set E} (ho : IsOpen U) :
    0 < (ENNReal.ofReal a • (singularRadialMeasure μ).map Q) U ↔
      (U ∩ Set.range Q).Nonempty := by
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply Q.continuous.measurable ho.measurableSet]
  constructor
  · intro hp
    by_contra hn
    have he : Q ⁻¹' U = ∅ := eq_empty_of_forall_notMem fun x hx => hn ⟨Q x,hx,x,rfl⟩
    simp [he] at hp
  rintro ⟨_,hy,x,rfl⟩
  apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne'
  apply ne_of_gt
  have h := ho.preimage Q.continuous
  by_cases hz : (0:E) ∈ Q ⁻¹' U
  · obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp h 0 hz
    apply lt_of_lt_of_le _ (measure_mono hi)
    rw [singularRadialMeasure_ball μ hr]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp h x hy
  exact (radial_open_finite μ isOpen_ball ⟨x,mem_ball_self hr⟩
    (fun hx => hz (hi hx)) isBounded_ball).1.trans_le (measure_mono hi)
end P21481
