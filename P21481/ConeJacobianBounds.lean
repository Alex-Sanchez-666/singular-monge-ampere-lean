import P21481.ConeModelEnergy
import P21481.ConeModelScale
import P21481.ConeJacobianForm
import P21481.ConeHessianEnergy
import P21481.DetCompareForms
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem cone_jacobian_bounds {l n a : ℕ} (hd : Module.finrank ℝ E = l+n+1)
    (hn : Module.finrank ℝ V = n) (hl : l = a+n+2) (ha : 0 < a)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hw : IsOpen W) (hk : IsCompact (closure W))
    (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let S := coneScale e l a W
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ z ∈ sectionCone e W,
      b*S z^(l+n) ≤ |(fderiv ℝ F z).det| ∧ |(fderiv ℝ F z).det| ≤ B*S z^(l+n) := by
  intro k
  have hl' : 0 < l := by omega
  obtain ⟨b,B,hb,hB,hscale⟩ := coneModel_scale hd hn hl he ho hw hk hc h0 hgeom
  obtain ⟨p,P,hp,hP,hmodel⟩ := cone_model_energy a hl' he ho hw hk hc h0 hgeom
  filter_upwards [cone_hessian_energy ha (show a+1 < l by omega) e hw hk hc h0 hgeom] with τ ht
  obtain ⟨c,C,hc',hC,henergy⟩ := ht
  intro F S
  let d := Module.finrank ℝ E
  refine ⟨(c*p)^d*b,(C*P)^d*B,by positivity,by positivity,?_⟩
  intro y hy
  obtain ⟨hs,hpos,hform⟩ := hmodel y hy
  obtain ⟨hj,hline⟩ := cone_jacobian_form a τ hl' hw hk hc h0 hgeom hy
  have hd' := det_compare_forms (mul_pos hc' hp) (mul_pos hC hP) hs hj hpos (by
    intro v
    rw [ContinuousLinearMap.coe_coe,hline,mul_assoc,mul_assoc C]
    exact ⟨(mul_le_mul_of_nonneg_left (hform v).1 hc'.le).trans (henergy y hy v).1,
      (henergy y hy v).2.trans (mul_le_mul_of_nonneg_left (hform v).2 hC.le)⟩)
  rw [mul_assoc,mul_assoc ((C*P)^d)]
  exact ⟨(mul_le_mul_of_nonneg_left (hscale y hy).1 (by positivity : 0 ≤ (c*p)^d)).trans hd'.1,
    hd'.2.trans (mul_le_mul_of_nonneg_left (hscale y hy).2 (by positivity : 0 ≤ (C*P)^d))⟩
end P21481
