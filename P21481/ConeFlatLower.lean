import P21481.FlatSharp
import P21481.PrescribedCone
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

open scoped InnerProductSpace ContDiff
variable {V : Submodule ℝ E} {e : E} {W : Set V}

theorem cone_flat_lower {l a n : ℕ} (hr : Module.finrank ℝ E = l+n+1)
    (hl : l = a+n+2) (ha : 0 < a) {τ : ℝ} (ht : 0 < τ)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hw : IsOpen W) (hb : Bornology.IsBounded W)
    (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    let F := angularRank e l a (coneFactor a τ k) (coneFactorD a τ k)
    let S := rankSublevel (sectionCone e W) F
    ∀ y ∈ S, ‖y‖ ^ flatExponent (Module.finrank ℝ E) (n+1) ≤
      ‖(Submodule.span ℝ (outerNormals S 0)).orthogonalProjectionOnto y‖ := by
  intro k F S y hy
  have hneg : -e ∈ outerNormals S 0 := by
    intro z hz
    rw [sub_zero,inner_neg_left]
    exact neg_nonpos.mpr hz.1.1.le
  have hℓ : 0 < l := by omega
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (hw.mem_nhds h0) hb
    (curved_of_geometry hw hc h0 hgeom)
  have hW := gaugeSq_sublevel hw hc h0
  have hcont : Continuous (gaugeSq W) := (continuous_gauge hc (hw.mem_nhds h0)).pow 2
  have hne (z : V) (h : 0 < gaugeSq W z) : z ≠ 0 := by intro he'; simp [he',gaugeSq] at h
  have hk : ContDiffOn ℝ ∞ k W := fun z h =>
    (coneKernel_smooth hcont (by positivity : 0 < (l:ℝ)⁻¹)
      (fun v hv => hs v (hne v hv)) ((hW z).mp h)).contDiffWithinAt
  have hp : ∀ w ∈ W, 1 ≤ angularEuler a (coneFactor a τ k) (coneFactorD a τ k) w := by
    intro w h
    rw [coneFactor_euler ha τ h hw hc h0 hk]
    exact le_add_of_le_of_nonneg (by exact_mod_cast ha)
      (mul_nonneg ht.le (coneKernel_positive _ _ w).le)
  exact flat_projection_lower (l:=l) (k:=a+1) (by omega) (by omega) (by omega)
    he hneg hy.1.1 (angularSublevel_bound (d:=Module.finrank ℝ E) (by omega) he ho
      (by omega) hp hy).1.le
end P21481
