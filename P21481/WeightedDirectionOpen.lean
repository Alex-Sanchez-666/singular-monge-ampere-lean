import P21481.Radial
open MeasureTheory Set
open scoped ENNReal
namespace P21481
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem weighted_direction_open (ν : Measure X) [ν.IsOpenPosMeasure]
    {w : X → ℝ≥0∞} (hw : Measurable w) (hp : ∀ x, 0 < w x)
    {G : X → Y} (hg : Continuous G) {c : ℝ≥0∞} (hc : 0 < c)
    {U : Set Y} (ho : IsOpen U) :
    0 < (c • (ν.withDensity w).map G) U ↔ (U ∩ Set.range G).Nonempty := by
  have hs : Function.support w = univ := eq_univ_of_forall fun x => (hp x).ne'
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hg.measurable ho.measurableSet,
    withDensity_apply _ (hg.measurable ho.measurableSet)]
  have he : 0 < ∫⁻ x in G ⁻¹' U, w x ∂ν ↔ 0 < ν (G ⁻¹' U) := by
    rw [setLIntegral_pos_iff hw,hs,univ_inter]
  constructor
  · intro h
    by_contra hn
    have hm : G ⁻¹' U = ∅ := eq_empty_of_forall_notMem fun x hx => hn ⟨G x,hx,x,rfl⟩
    simp [hm] at h
  rintro ⟨_,hu,x,rfl⟩
  exact ENNReal.mul_pos hc.ne' (he.mpr ((ho.preimage hg).measure_pos ν ⟨x,hu⟩)).ne'
end P21481
