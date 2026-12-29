import P21481.BlockEnergy
import P21481.ConeModelDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem cone_model_energy {l : ℕ} (a : ℕ) (hl : 0 < l) (he : ‖e‖ = 1) (ho : e ∈ Vᗮ)
    (hw : IsOpen W) (hk : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let g := angularIntegral a (coneKernel (l:ℝ)⁻¹ (gaugeSq W))
    ∃ p P : ℝ, 0 < p ∧ 0 < P ∧ ∀ y ∈ sectionCone e W,
      let D := coneModel (V:=V) ⟨e,ho⟩ l a W y
      D.IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪D v,v⟫) ∧ ∀ v,
      let A := lineSecond g (sectionAngle V e y) (angleDerivative V e y v)
      let Z := rayMono e l a y * (radialEnergy e y v + A)
      p*⟪D v,v⟫ ≤ Z ∧ Z ≤ P*⟪D v,v⟫ := by
  intro g
  let β := (l:ℝ)⁻¹
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨c,C,_,_,hc',hC,_,_,H⟩ := angular_model_bounds a hb hw hk hc h0 hgeom
  obtain ⟨R,hR⟩ := hk.bddAbove_image ((continuous_norm : Continuous (fun z : V => ‖z‖)).pow 2).continuousOn
  let M := max 0 R
  have hM : 0 ≤ M := le_max_left _ _
  let P := 3+2*M+C
  have hP : 0 < P := by unfold P; positivity
  refine ⟨min 1 c,P,by positivity,hP,?_⟩
  intro y hy D
  let w := sectionAngle V e y
  let T := angularModel (gaugeSq W) w β
  let B := coneBlocks (V:=V) ⟨e,ho⟩ y w T
  have hq := (gaugeSq_sublevel hw hc h0 w).mp hy.2
  have hsym : B.IsSymmetric := coneBlocks_symmetric ho hy.1 (angularModel_positive hq β).1
  have ht (u : V) : ‖u‖^2 ≤ ⟪T u,u⟫ := by
    have hd := sub_pos.mpr hq
    have hd' := sub_le_self 1 (show 0 ≤ gaugeSq W w from sq_nonneg _)
    have h1 : 1 ≤ (1-gaugeSq W w)^(-β) := by
      rw [Real.rpow_neg hd.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hd β)).mpr (Real.rpow_le_one hd.le hd' hb.le)
    rw [show T = angularModel (gaugeSq W) w β from rfl,angularModel_form]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) h1)
  have hbound : ‖w‖^2 ≤ M :=
    (show ‖w‖^2 ≤ R from hR (mem_image_of_mem _ (subset_closure hy.2))).trans (le_max_right _ _)
  have hcomp := block_energy_estimates hM hC he ho hy.1 hbound T ht g (H w hy.2).2
  have hpos := rayMono_pos hy.1 l a
  have hD (v : E) : ⟪D v,v⟫ = rayMono e l a y * ⟪B v,v⟫ :=
    real_inner_smul_left _ _ _
  refine ⟨?_,?_,?_⟩
  · intro x v
    change ⟪(rayMono e l a y • B) x,v⟫ = ⟪x,(rayMono e l a y • B) v⟫
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hsym]
  · intro v hv
    rw [hD]
    apply mul_pos hpos
    have hy' := ray_ne_zero hy.1
    have hj : 0 < radialEnergy e y v := by unfold radialEnergy; positivity
    let hu := angleDerivative V e y v
    have hg := (mul_nonneg hc'.le ((sq_nonneg _).trans (ht hu))).trans ((H w hy.2).2 hu).1
    have hz := (add_pos_of_pos_of_nonneg hj hg).trans_le (hcomp v).2
    exact pos_of_mul_pos_right hz hP.le
  intro v A Z
  rw [hD,mul_left_comm (min _ _),mul_left_comm P]
  exact ⟨mul_le_mul_of_nonneg_left (hcomp v).1 hpos.le,
    mul_le_mul_of_nonneg_left (hcomp v).2 hpos.le⟩
end P21481
