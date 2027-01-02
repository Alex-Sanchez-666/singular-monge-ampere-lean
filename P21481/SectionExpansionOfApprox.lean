import P21481.SectionMatchHeight
import P21481.SectionRemoveLinear
import P21481.AlexandrovExpansion
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [FiniteDimensional ℝ E] in
theorem section_expansion_of_approx {θ : ℝ} {P : E →L[ℝ] E}
    (hh : 0 < h) (hθ : 0 < θ) (ht : θ < 1) (hs : P.IsSymmetric)
    (he : ∀ η : ℝ, 0 < η → ∃ c > (0:ℝ), ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i : ℕ in atTop, ∃ g : E, ∀ z : E, ‖z‖ < c * Real.sqrt (h*θ^i) →
        0 ≤ u (x+z) - u x - ⟪p,z⟫ ∧
        |u (x+z) - u x - ⟪p,z⟫ - ⟪g,z⟫ - ⟪P z,z⟫/2| ≤ η*‖z‖^2 + δ*(h*θ^i)) :
    SecondExpansion u x p P := by
  refine ⟨hs,?_⟩
  intro ε hε
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  let α := min 1 (η/(‖P‖+1))
  have hα : 0 < α := by unfold α; positivity
  have hk : α*‖P‖ ≤ η := (mul_le_mul_of_nonneg_left
    (show ‖P‖ ≤ ‖P‖+1 by linarith) hα.le).trans
      ((le_div_iff₀ (by positivity : 0 < ‖P‖+1)).mp (min_le_right _ _))
  obtain ⟨c,hc,hc'⟩ := he η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc' (η*α*(c^2*θ)) (by positivity))
  have hn : Tendsto (fun v : E => ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0:E))
  filter_upwards [hn.eventually (section_match_height hh hc hθ ht N)] with v hv
  by_cases hz : v = 0
  · simp [hz]
  obtain ⟨i,hi,hr,hl⟩ := hv (norm_pos_iff.mpr hz)
  obtain ⟨g,hg⟩ := hN i hi
  rw [show ε = 5*η by unfold η; ring]
  apply section_remove_linear (F:=fun z => u (x+z) - u x - ⟪p,z⟫) (g:=g)
    hη hα (min_le_left _ _) hk
  intro z hz'
  obtain ⟨h1,h2⟩ := hg z (hz'.trans_lt hr)
  refine ⟨h1,h2.trans ?_⟩
  rw [mul_assoc (η*α) (c^2*θ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))
end P21481
