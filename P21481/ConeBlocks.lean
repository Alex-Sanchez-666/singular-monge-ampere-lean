import P21481.RayPotential
import P21481.ConeShear
import P21481.AxialBlock
import P21481.OrthogonalBlocks
import P21481.FormPull
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def coneBlocks (e : Vᗮ) (y : E) (w : V) (T : V →ₗ[ℝ] V) : E →ₗ[ℝ] E :=
  formPull (coneShear (e:E) w)
    (orthogonalBlocks V ((⟪(e:E),y⟫^2)⁻¹ • T) (axialBlock e (‖y‖^2) ⟪(e:E),y⟫))

theorem coneBlocks_det {l n : ℕ} (hd : Module.finrank ℝ E = l+n+1)
    (hn : Module.finrank ℝ V = n) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hb : 0 < ⟪e,y⟫) (w : V) (T : V →ₗ[ℝ] V) :
    (coneBlocks (V:=V) ⟨e,ho⟩ y w T).det =
      T.det * (1+⟪e,y⟫^2/‖y‖^2) / ((‖y‖^2)^l * ⟪e,y⟫^(2+2*n)) := by
  have hy := ray_ne_zero hb
  have hv : Module.finrank ℝ Vᗮ = l+1 := by
    have := V.finrank_add_finrank_orthogonal
    omega
  rw [coneBlocks,formPull_det (coneShear_det ho w),orthogonalBlocks_det,
    LinearMap.det_smul,hn,axialBlock_det hv (show ‖(⟨e,ho⟩ : Vᗮ)‖ = 1 from he)
      (by positivity) hb]
  rw [inv_pow,pow_add,pow_mul]
  ring

theorem coneBlocks_pair (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫) (T : V →ₗ[ℝ] V) (x v : E) :
    let P := Vᗮ.orthogonalProjectionOnto
    let U := angleDerivative V e y
    ⟪coneBlocks (V:=V) ⟨e,ho⟩ y (sectionAngle V e y) T x,v⟫ =
      ⟪T (U x),U v⟫ + (⟪P x,P v⟫/‖y‖^2 + ⟪e,x⟫*⟪e,v⟫/⟪e,y⟫^2) := by
  intro P U
  have hy := ray_ne_zero hb
  obtain ⟨hx,hx',_⟩ := coneShear_coords ho hb x
  obtain ⟨hv,hv',_⟩ := coneShear_coords ho hb v
  rw [coneBlocks,formPull_pair,orthogonalBlocks_pair,hx,hx',hv,hv',
    axialBlock_pair _ _ _ (by positivity) hb,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨e,ho⟩ : Vᗮ),
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨e,ho⟩ : Vᗮ),
    LinearMap.smul_apply,map_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right]
  unfold U
  dsimp only
  congr 1
  field_simp
end P21481
