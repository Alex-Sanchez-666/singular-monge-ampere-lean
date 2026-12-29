import P21481.AngularModelBounds
import P21481.AngularModelPositive
import P21481.DetCompareForms
import P21481.GradientHessian
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E}

theorem angular_hessian_det {β : ℝ} (a : ℕ) (hb : 0 < β)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ E = 1 ∨ PositiveBoundaryCurvature W) :
    let q := gaugeSq W
    let V := angularIntegral a (coneKernel β q)
    ∃ p P : ℝ, 0 < p ∧ 0 < P ∧ ∀ z ∈ W,
      let δ := 1-q z
      let R := δ*(δ^β)^(Module.finrank ℝ E)
      p/R ≤ |(fderiv ℝ (gradient V) z).det| ∧ |(fderiv ℝ (gradient V) z).det| ≤ P/R := by
  intro q V
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hq (z : E) (h : z ∈ W) : q z < 1 := (gaugeSq_sublevel ho hc h0 z).mp h
  have ht : Continuous q := (continuous_gauge hc (ho.mem_nhds h0)).pow 2
  have hne (z : E) (h : 0 < q z) : z ≠ 0 := by intro he; simp [he,q,gaugeSq] at h
  have hk : ContDiffOn ℝ ∞ (coneKernel β q) W :=
    fun z h => (coneKernel_smooth ht hb (fun y hy => hs y (hne y hy)) (hq z h)).contDiffWithinAt
  obtain ⟨c,C,b,B,hc',hC,hb',hB,H⟩ := angular_model_bounds a hb ho hw hc h0 hgeom
  let n := Module.finrank ℝ E
  refine ⟨c^n*b,C^n*B,by positivity,by positivity,?_⟩
  intro z h δ R
  have hd : 0 < δ := sub_pos.mpr (hq z h)
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨hT,hpos⟩ := angularModel_positive (hq z h) β
  obtain ⟨hF,hform⟩ := gradient_hessian_form
    ((angularIntegral_smooth a ho hc h0 hk).contDiffAt (ho.mem_nhds h))
  obtain ⟨⟨h1,h2⟩,h3⟩ := H z h
  have hh := det_compare_forms hc' hC hT hF (fun v => hpos v) (by
    intro v
    rw [ContinuousLinearMap.coe_coe,hform]
    exact h3 v)
  have hp : 0 < (angularModel q z β).det := (div_pos hb' hr).trans_le h1
  rw [abs_of_pos hp] at hh
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h1 (pow_nonneg hc'.le n)).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hC.le n))⟩
end P21481
