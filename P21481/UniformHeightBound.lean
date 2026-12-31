import P21481.EntirePotential
import P21481.EntireSectionJohn
import P21481.PairedCoordinates
import P21481.ViewMassVolume
import P21481.SectionFunctionalBounds
open MeasureTheory Metric Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem uniform_height_bound (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, ∀ u : EntirePotential μ, u.Pinched (1/2) → ∀ t > 0, u.P t ≤ C := by
  let d := Module.finrank ℝ E
  let M := 2 * (d:ℝ)
  let c := μ.real (ball (0:E) (1/2)) / (9/2)
  let B := (c⁻¹ ^ d) ^ (1 / ((d+1:ℕ):ℝ))
  let β := ((d:ℝ)+1)⁻¹
  let γ := 1-β
  have hg : 0 ≤ γ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  have hd : 0 < d := Module.finrank_pos
  have hM : 0 < M := by unfold M; positivity
  refine ⟨(1+γ)*(1+1/β^2)*(B*μ.real (closedBall (0:E) M)),?_⟩
  intro u hu t ht
  have hm (S : Set E) (hS : MeasurableSet S) :
      ENNReal.ofReal (1-1/2) * singularRadialMeasure μ S ≤ μ (slopeImage univ u.f S) ∧
      μ (slopeImage univ u.f S) ≤ ENNReal.ofReal (1+1/2) * singularRadialMeasure μ S := by
    rw [← u.mass S hS]
    exact hu S hS
  obtain ⟨L,a,hi,ho⟩ := entire_section_john μ ht (le_refl (1/2)) u.convex u.nonneg
    (fun S hS => (hm S hS).1)
  obtain ⟨T,D,hpair,hDT,_⟩ := paired_coordinates L ht one_pos
  have hv := (view_mass_volume μ T L D ht (div_pos ht one_pos) hM (le_refl (1/2))
    hpair hDT u.convex u.nonneg u.zero hi ho hm).2.2.2.2
  have he : (d:ℝ) / ((d+1:ℕ):ℝ) = γ := by
    unfold γ β
    push_cast
    field_simp
    ring
  have hv' : volumeFactor L ≤ B * t^γ := by rw [← he]; exact hv
  let K := entireSection u.convex u.nonneg t
  have hk : (K:Set E) = sectionAt univ u.f t := entireSection_coe _ _ ht
  have hin : (K:Set E) ⊆ L '' closedBall (0:E) M := by
    rw [hk]
    intro y hy
    exact ⟨L.symm y,ho (show L (L.symm y) ∈ sectionAt univ u.f t by simpa using hy),L.apply_symm_apply y⟩
  have hl := measure_mono (μ := μ) hin
  rw [scaled_slope_measure] at hl
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (volumeFactor_pos L).le] at hr
  apply le_trans (section_functional_bounds μ u.nonneg ht hk u.mass β hg).2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < t^γ),mul_right_comm B]
  exact hr.trans (mul_le_mul_of_nonneg_right hv' ENNReal.toReal_nonneg)

end P21481
