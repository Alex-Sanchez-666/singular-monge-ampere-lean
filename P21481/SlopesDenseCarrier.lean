import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem slopes_dense_on_carrier {H : E → ℝ} (hc : ConvexOn ℝ univ H) (h0 : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (V : Submodule ℝ E)
    (hp : 0 < μ (slopeImage univ H univ))
    (hz : μ (slopeImage univ H (V : Set E)ᶜ) = 0) :
    closure (dualEffective H) ⊆ closure (slopeImage univ H (V : Set E)) := by
  have hpos : ∃ n : ℕ, 0 < μ (sectionAt univ H n) := by
    by_contra! h
    have hsub : slopeImage univ H univ ⊆ ⋃ n : ℕ, sectionAt univ H n := by
      rintro p ⟨x,_,hx⟩
      obtain ⟨n,hn'⟩ := exists_nat_gt (‖x‖*‖p‖)
      exact mem_iUnion.mpr ⟨n,sectionAt_mono hn'.le (slope_mem_section hx (hn x))⟩
    exact hp.not_ge ((measure_mono hsub).trans_eq
      (measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h n)))
  obtain ⟨n,hn'⟩ := hpos
  apply closure_minimal _ isClosed_closure
  rintro p ⟨t,_,ht⟩
  let s := max t (n:ℝ)
  let K := sectionAt univ H s
  have hkp : 0 < μ K := hn'.trans_le (measure_mono (sectionAt_mono (le_max_right _ _)))
  have hkc := sectionAt_convex univ H s
  have hi : (interior K).Nonempty := by
    by_contra h
    have hsub : K ⊆ frontier K := fun y hy => ⟨subset_closure hy, fun h' => h ⟨y,h'⟩⟩
    exact hkp.not_ge ((measure_mono hsub).trans_eq (hkc.addHaar_frontier μ))
  have hs : interior K ⊆ closure (slopeImage univ H (V : Set E)) := by
    intro y hy
    by_contra h
    let U := interior K ∩ (closure (slopeImage univ H (V : Set E)))ᶜ
    have ho : IsOpen U := isOpen_interior.inter isClosed_closure.isOpen_compl
    have hsub : U ⊆ slopeImage univ H (V : Set E)ᶜ := by
      intro z hz'
      obtain ⟨x,hx⟩ := section_interior_has_rank hc h0 hz'.1
      exact ⟨x,fun hv => hz'.2 (subset_closure ⟨x,hv,hx⟩),hx⟩
    exact (ho.measure_pos μ ⟨y,hy,h⟩).not_ge ((measure_mono hsub).trans_eq hz)
  apply closure_minimal hs isClosed_closure
  rw [hkc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure (sectionAt_mono (le_max_left _ _) ht)

end P21481
