import P21481.ConeBlocks
import P21481.AngularModelBounds
import P21481.ConeDetAlgebra
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def coneModel (e : Vᗮ) (l a : ℕ) (W : Set V) (y : E) : E →ₗ[ℝ] E :=
  let w := sectionAngle V (e:E) y
  rayMono (e:E) l a y • coneBlocks e y w (angularModel (gaugeSq W) w (l:ℝ)⁻¹)

theorem coneModel_det {l n a : ℕ} (hd : Module.finrank ℝ E = l+n+1)
    (hn : Module.finrank ℝ V = n) (hl : l = a+n+2) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W) (hy : y ∈ sectionCone e W) :
    let w := sectionAngle V e y
    (coneModel (V:=V) ⟨e,ho⟩ l a W y).det =
      (1-gaugeSq W w+‖gradient (gaugeSq W) w‖^2) * (1+⟪e,y⟫^2/‖y‖^2) *
        coneScale e l a W y ^ (l+n) := by
  intro w
  have hq := (gaugeSq_sublevel hw hc h0 w).mp hy.2
  have hh := cone_scale_power hl hw hc h0 hy
  unfold coneModel
  dsimp only
  rw [LinearMap.det_smul,hd,coneBlocks_det hd hn he ho hy.1,
    angularModel_det hq,hn,← hh]
  unfold w
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end P21481
