import P21481.RadialLocalization
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Uniform inner width of a truncated dual section. The center of
the inscribed ball in K_t/t can be fixed for all small t at each scale. -/
theorem radial_section_width (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u) :
    ∃ R > 0, closedBall (0:E) R ⊆ D ∧
      ∀ M > (0:ℝ), ∃ c : E, ∃ δ > 0, ∀ t ∈ Ioc 0 δ,
        (∀ w : E, ‖w‖ ≤ M → t • (c+w) ∈ sectionAt (closedBall (0:E) R) u t) ∧
        ∀ e : E, ‖e‖ = 1 → ∀ b l : ℝ,
          (∀ y ∈ sectionAt (closedBall (0:E) R) u t, |⟪y,e⟫ - b| ≤ l) → M*t ≤ l := by
  obtain ⟨R,hr,hD,hloc⟩ := localize_radial_zeroes ho hc hu hn hma
  let S := closedBall (0:E) R
  let Z := {x ∈ S | u x ≤ 0}
  have hcont := (hc.continuousOn ho).mono hD
  have hk : IsCompact Z := (isCompact_closedBall (0:E) R).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  have hconv : Convex ℝ Z := (hc.subset hD (convex_closedBall _ _)).convex_le 0
  have hsub : Z.extremePoints ℝ ⊆ {(0:E)} ∪ sphere 0 R := by
    apply extreme_of_exposed_closed hk hconv (isClosed_singleton.union isClosed_sphere)
    intro z hz' p hp
    by_cases he : z = 0
    · exact Or.inl he
    exact Or.inr (hloc z hz'.1 (le_antisymm hz'.2 (hn z (hD hz'.1))) he p hp)
  have hz : (0:E) ∈ S := mem_closedBall_self hr.le
  have he := zero_extreme ho (hD hz) hc hu hn hma hD hz
  obtain ⟨v,r,hp,hpolar⟩ := polar_interior_of_extreme_sphere hk hconv he hr
    (fun z hz' h => (hsub hz').resolve_left h)
  refine ⟨R,hr,hD,?_⟩
  intro M hM
  obtain ⟨c,δ,hδ,H⟩ := section_contains_translate (isCompact_closedBall _ _) hcont
    (fun z hz' => hn z (hD hz')) hp (v:=v) (fun y hy z hz' h => hpolar y hy z ⟨hz',h.le⟩) hM
  exact ⟨c,δ,hδ,fun t ht => ⟨H t ht,fun _ h _ _ hh => section_strip_width hM h (H t ht) hh⟩⟩
end P21481
