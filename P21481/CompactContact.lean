import P21481.InteriorLocalization
import P21481.AffineTilt
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A compact contact set in the open domain is a singleton when the
local comparisons hold at every nonzero point of the contact set. -/
theorem compact_contact_unique (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (ho : IsOpen D) (hc : ConvexOn ℝ D u) {p : E}
    {Z : Set E} (hk : IsCompact Z) (hZ : Z = {x ∈ D | p ∈ slopes D u x})
    (H : ∀ e ∈ Z, e ≠ 0 → ∃ R c C : ℝ, 0 < R ∧ 0 < c ∧ 0 < C ∧
      closedBall e R ⊆ D ∧ ∀ A : Set E, IsOpen A → A ⊆ closedBall e R →
        μ (slopeImage D u A) ≠ ⊤ ∧ c * μ.real A ≤ μ.real (slopeImage D u A) ∧
          μ.real (slopeImage D u A) ≤ C * μ.real A) : Z.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨e,he,hm⟩ := hk.exists_isMaxOn ⟨x,hx⟩ continuous_norm.continuousOn
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ Z, z ≠ e := by
    by_cases h : x = e
    · exact ⟨y,hy,by exact fun h' => hxy (h.trans h'.symm)⟩
    exact ⟨x,hx,h⟩
  have h0 : e ≠ 0 := by
    intro h
    have h1 : ‖z‖ ≤ ‖e‖ := hm hz
    rw [h,norm_zero] at h1
    exact hne ((norm_le_zero_iff.mp h1).trans h.symm)
  obtain ⟨R,c,C,hR,hc0,hC,hD,hma⟩ := H e he h0
  have hex := quadratic_exposes (Z:=Z) (x:=e) (p:=(0:E)) one_pos (by
    intro w hw
    simpa using pow_le_pow_left₀ (norm_nonneg w) (show ‖w‖ ≤ ‖e‖ from hm hw) 2)
  have hem := he
  rw [hZ] at hem
  let v := fun w => u w - 1 * (⟪p,w-e⟫ + u e)
  have hv : ConvexOn ℝ D v := affine_tilt_convex hc e p 1 (u e)
  have hn (w : E) (hw : w ∈ D) : 0 ≤ v w := by
    unfold v
    linarith [hem.2 w hw]
  have hzero : Z = {w ∈ D | v w = 0} := by
    rw [hZ]
    ext w
    refine and_congr_right fun hw => ?_
    constructor
    · intro h
      have ht := h e hem.1
      rw [inner_sub_right] at ht
      have hh := hn w hw
      unfold v at hh ⊢
      rw [inner_sub_right] at hh ⊢
      linarith
    intro h t ht
    have hh := hem.2 t ht
    unfold v at h
    rw [inner_sub_right] at hh h ⊢
    linarith
  rw [hzero] at he hz hex
  refine no_exposed_interior μ hv hn hR hD ((hv.continuousOn ho).mono hD)
    he.2 hz.1 hz.2 hne hc0 hC ?_ hex
  intro A hA hsub
  simp only [v,measureReal_def,affine_tilt_mass]
  exact hma A hA hsub
end P21481
