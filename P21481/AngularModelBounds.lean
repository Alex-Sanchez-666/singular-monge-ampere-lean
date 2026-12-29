import P21481.AngularModel
import P21481.NormalCoefficient
import P21481.AngularHessianBounds
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E}

theorem angular_model_bounds {β : ℝ} (a : ℕ) (hb : 0 < β)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ E = 1 ∨ PositiveBoundaryCurvature W) :
    let q := gaugeSq W
    let V := angularIntegral a (coneKernel β q)
    ∃ c C b B : ℝ, 0 < c ∧ 0 < C ∧ 0 < b ∧ 0 < B ∧ ∀ z ∈ W,
      let T := angularModel q z β
      let δ := 1-q z
      let P := δ*(δ^β)^(Module.finrank ℝ E)
      (b/P ≤ LinearMap.det T ∧ LinearMap.det T ≤ B/P) ∧
      ∀ v, c*⟪T v,v⟫ ≤ lineSecond V z v ∧ lineSecond V z v ≤ C*⟪T v,v⟫ := by
  intro q V
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hq (z : E) (h : z ∈ W) : 0 ≤ q z ∧ q z < 1 :=
    ⟨sq_nonneg _,(gaugeSq_sublevel ho hc h0 z).mp h⟩
  obtain ⟨b,B,hb',hB,hN⟩ := normal_coefficient_bounds hs (gaugeSq_scale W) hq hw
  obtain ⟨c,C,hc',hC,hH⟩ := angular_hessian_bounds a hb ho hw hc h0 hgeom
  refine ⟨c,C,b,B,hc',hC,hb',hB,?_⟩
  intro z h T δ P
  have hd : 0 < δ := sub_pos.mpr (hq z h).2
  have hp : 0 < P := by unfold P; positivity
  constructor
  · rw [show T = angularModel q z β from rfl,angularModel_det (hq z h).2]
    exact ⟨div_le_div_of_nonneg_right (hN z h).1 hp.le,
      div_le_div_of_nonneg_right (hN z h).2 hp.le⟩
  intro v
  rw [show T = angularModel q z β from rfl,angularModel_form]
  exact hH z h v
end P21481
