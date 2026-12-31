import P21481.ClosedSublevelIntegral
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open scoped RealInnerProductSpace

theorem plateau_domain {D K : Set E} {G : E → ℝ} {β : ℝ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hne : D.Nonempty) (hb : 0 < β)
    (he : ∀ v : ℝ, 0 < v → v ^ β • K =
      {z | (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    D = interior {z | ∃ r : ℝ, 0 < r ∧ z ∈ r • K} := by
  apply Set.Subset.antisymm
  · apply interior_maximal _ ho
    intro x hx
    let v := max 1 (G x)
    have hv : 0 < v := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨v ^ β,by positivity,?_⟩
    rw [he v hv]
    exact subset_closure (show (x,v) ∈ {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}
      from ⟨hx,le_max_right _ _⟩)
  · have hd : {z | ∃ r : ℝ, 0 < r ∧ z ∈ r • K} ⊆ closure D := by
      rintro z ⟨r,hr,hz⟩
      have hh := he (r ^ β⁻¹) (by positivity)
      rw [← Real.rpow_mul hr.le,inv_mul_cancel₀ hb.ne',Real.rpow_one] at hh
      rw [hh] at hz
      have hsub : closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} ⊆
          Prod.fst ⁻¹' closure D :=
        closure_minimal (fun _ h => subset_closure h.1) (isClosed_closure.preimage continuous_fst)
      exact hsub hz
    have hn : (interior D).Nonempty := by rwa [ho.interior_eq]
    simpa only [hc.1.interior_closure_eq_interior_of_nonempty_interior hn, ho.interior_eq]
      using interior_mono hd

end P21481
