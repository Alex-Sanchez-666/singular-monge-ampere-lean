import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def rankSlab (z : E) (δ v : ℝ) : Set E := {x | ‖x‖ < δ ∧ |⟪z,x⟫| ≤ 4*v}

omit [FiniteDimensional ℝ E] in
theorem rankSlab_measurable (z : E) (δ v : ℝ) : MeasurableSet (rankSlab z δ v) :=
  (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (show Continuous (fun x : E => ⟪z,x⟫) from
      continuous_const.inner continuous_id).abs continuous_const).measurableSet

theorem projected_slab_bound (W : Submodule ℝ E) [Nontrivial W]
    (T : W ≃ₗ[ℝ] W) (hT : LinearMap.adjoint T.toLinearMap = T.toLinearMap)
    (ν : Measure W) [ν.IsAddHaarMeasure] {d : ℝ≥0∞} (hd : d ≠ ∞)
    {ρ : Measure E} (hρ : (d • singularRadialMeasure ν).map (fun p : W => (T p:E)) = ρ)
    {z : W} (hz : z ≠ 0) :
    ∃ δ A : ℝ, 0 < δ ∧ ∀ v ∈ Ioc (0:ℝ) 1, ∀ y : E, T (W.orthogonalProjectionOnto y) = z →
      ρ (rankSlab y δ v) ≠ ∞ ∧ ρ.real (rankSlab y δ v) ≤ A*v*Real.log (Real.exp 1/v) := by
  let L := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let δ := (‖L‖+1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let e : W := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  obtain ⟨C,_,hc⟩ := slab_radial ν he (div_pos (by norm_num : (0:ℝ) < 4) hn)
  refine ⟨δ,d.toReal*C,hδ,?_⟩
  intro v hv y hy
  let S := {p : W | ‖p‖ < 1 ∧ |⟪e,p⟫| ≤ (4/‖z‖)*v}
  have hs : (fun p : W => (T p:E)) ⁻¹' rankSlab y δ v ⊆ S := by
    intro p hp
    change ‖T p‖ < δ ∧ |⟪y,(T p:E)⟫| ≤ 4*v at hp
    constructor
    · have hl : ‖p‖ ≤ ‖L‖ * ‖T p‖ := by
        simpa only [show L (T p) = p from T.symm_apply_apply p] using L.le_opNorm (T p)
      have ht := (lt_div_iff₀ (by positivity : 0 < ‖L‖+1)).mp (show ‖T p‖ < 1 / (‖L‖+1) by rw [one_div]; exact hp.1)
      nlinarith [norm_nonneg (T p)]
    have hi : ⟪z,p⟫ = ⟪y,(T p:E)⟫ := by
      have hh := LinearMap.adjoint_inner_left T.toLinearMap p (W.orthogonalProjectionOnto y)
      rw [hT] at hh
      rw [← hy,← W.inner_orthogonalProjectionOnto_eq_of_mem_right (T p) y]
      exact hh
    unfold e
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hn),hi]
    convert mul_le_mul_of_nonneg_left hp.2 (inv_pos.mpr hn).le using 1
    ring
  have hf : singularRadialMeasure ν S ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ⊆ ball 0 1 from
      fun _ hx => mem_ball_zero_iff.mpr hx.1) (μ := singularRadialMeasure ν))
    rw [singularRadialMeasure_ball ν one_pos]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable (fun p : W => (T p:E)) := (continuous_subtype_val.comp T.toLinearMap.continuous_of_finiteDimensional).measurable
  have hh : ρ (rankSlab y δ v) ≤ d * singularRadialMeasure ν S := by
    rw [← hρ,Measure.map_apply hm (rankSlab_measurable _ _ _),Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (measure_mono hs) zero_le
  have hfin := ENNReal.mul_ne_top hd hf
  refine ⟨ne_top_of_le_ne_top hfin hh,?_⟩
  have hu := ENNReal.toReal_mono hfin hh
  rw [ENNReal.toReal_mul] at hu
  refine hu.trans ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc,S,measureReal_def] using hc v hv)
    ENNReal.toReal_nonneg

end P21481
