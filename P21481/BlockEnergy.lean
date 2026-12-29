import P21481.ConeBlocks
import P21481.ProjectedEnergy
import P21481.EnergyTransfer
import P21481.RadialEstimates
import P21481.AngularModelPositive
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem coneBlocks_symmetric (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫) {T : V →ₗ[ℝ] V}
    (hs : T.IsSymmetric) :
    (coneBlocks (V:=V) ⟨e,ho⟩ y (sectionAngle V e y) T).IsSymmetric := by
  intro x v
  rw [real_inner_comm _ x,coneBlocks_pair ho hb,coneBlocks_pair ho hb]
  rw [hs,real_inner_comm (T _),real_inner_comm (Vᗮ.orthogonalProjectionOnto v),mul_comm ⟪e,x⟫]

theorem block_energy_estimates {M c C : ℝ} (hM : 0 ≤ M) (hC : 0 < C)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hb : 0 < ⟪e,y⟫)
    (hw : ‖sectionAngle V e y‖^2 ≤ M) (T : V →ₗ[ℝ] V) (ht : ∀ u, ‖u‖^2 ≤ ⟪T u,u⟫)
    (g : V → ℝ) (hg : ∀ u, c*⟪T u,u⟫ ≤ lineSecond g (sectionAngle V e y) u ∧
      lineSecond g (sectionAngle V e y) u ≤ C*⟪T u,u⟫) (v : E) :
    let B := coneBlocks (V:=V) ⟨e,ho⟩ y (sectionAngle V e y) T
    let D := radialEnergy e y v + lineSecond g (sectionAngle V e y) (angleDerivative V e y v)
    min 1 c * ⟪B v,v⟫ ≤ D ∧ D ≤ (3+2*M+C)*⟪B v,v⟫ := by
  intro B D
  let u := angleDerivative V e y v
  have hp := (projected_energy_bound he hb hw v).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ht u) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hh := energy_transfer (r:=‖Vᗮ.orthogonalProjectionOnto v‖^2/‖y‖^2)
    hC hM (by positivity) ((sq_nonneg _).trans (ht u)) (by positivity) (by positivity)
    hp (hg u).1 (hg u).2
  have hform : ⟪B v,v⟫ = ⟪T u,u⟫ +
      (‖Vᗮ.orthogonalProjectionOnto v‖^2/‖y‖^2 + (⟪e,v⟫/⟪e,y⟫)^2) := by
    unfold B
    rw [coneBlocks_pair ho hb]
    rw [real_inner_self_eq_norm_sq,← sq,div_pow]
  rw [hform]
  unfold D radialEnergy
  rw [V.norm_sq_eq_add_norm_sq_projection v,add_div]
  exact hh
end P21481
