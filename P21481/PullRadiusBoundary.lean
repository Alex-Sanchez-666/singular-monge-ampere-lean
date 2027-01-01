import P21481.PullRadiusMass
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem pull_radius_boundary {D : Set E} {v : E → ℝ} (ho : IsOpen D)
    (hv : ZeroBoundaryConvex D v) {t : ℝ} (ht : 0 < t) :
    ZeroBoundaryConvex ((fun x => t • x) ⁻¹' D) (pullRadius t v) := by
  have hcont : Continuous (fun x : E => t • x) := continuous_const.smul continuous_id
  have hi := MapsTo.closure
    (show MapsTo (fun x => t • x) ((fun x => t • x) ⁻¹' D) D from fun _ h => h) hcont
  apply ZeroBoundaryConvex.mul _ (by positivity : 0 ≤ (t⁻¹)^((Module.finrank ℝ E:ℝ)⁻¹))
  refine ⟨⟨?_,?_⟩,(hv.2.1.comp hcont.continuousOn hi).div_const t,?_⟩
  · intro x hx y hy a b ha hb he
    rw [mem_preimage,smul_add,smul_comm t a,smul_comm t b]
    exact hv.1.1 (show t • x ∈ D from hx) (show t • y ∈ D from hy) ha hb he
  · intro x hx y hy a b ha hb he
    have h := hv.1.2 (show t • x ∈ D from hx) (show t • y ∈ D from hy) ha hb he
    unfold rescaled
    rw [smul_add,smul_comm t a,smul_comm t b,smul_eq_mul,smul_eq_mul,
      ← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right h ht.le
  intro x hx
  have hf : t • x ∈ frontier D := by
    rw [frontier,(ho.preimage hcont).interior_eq] at hx
    exact ⟨hi hx.1,fun h => hx.2 (show t • x ∈ D from interior_subset h)⟩
  simp [rescaled,hv.2.2 _ hf]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem nested_zero_order (μ : Measure E) [μ.IsAddHaarMeasure]
    {D F : Set E} {v w : E → ℝ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hs : D ⊆ F) (hv : ZeroBoundaryConvex D v) (hw : ZeroBoundaryConvex F w)
    (hn : ∀ x ∈ F, w x ≤ 0)
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D v A) = singularRadialMeasure μ A)
    (hh : ∀ A ⊆ F, MeasurableSet A → μ (slopeImage F w A) = singularRadialMeasure μ A) :
    ∀ x ∈ D, w x ≤ v x := by
  apply radial_domain_comparison μ ho hb (Subset.refl _) hs hv.1 hv.2.1
    (hw.2.1.mono (closure_mono hs)) _ hm hh
  intro x hx
  rw [hv.2.2 _ hx]
  by_cases h : x ∈ F
  · exact hn x h
  exact (hw.2.2 _ ⟨closure_mono hs hx.1,fun h' => h (interior_subset h')⟩).le

end P21481
