import P21481.SlopeImageHeightMul
import P21481.EntireDilation
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise ENNReal

omit [FiniteDimensional ℝ E] in
theorem scaled_support_iff {b : ℝ} (hb : 0 < b) {u : E → ℝ} {x p : E} :
    b • p ∈ slopes univ (b • u) x ↔ p ∈ slopes univ u x := by
  simp only [slopes,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,real_inner_smul_left,← mul_add,
    mul_le_mul_iff_right₀ hb]

omit [FiniteDimensional ℝ E] in
theorem scaled_support_image {b : ℝ} (hb : 0 < b) (u : E → ℝ) (A : Set E) :
    slopeImage univ (b • u) A = b • slopeImage univ u A :=
  slope_image_height_mul univ A u hb

omit [FiniteDimensional ℝ E] in
theorem scaled_section {b : ℝ} (hb : 0 < b) (u : E → ℝ) (s : ℝ) :
    sectionAt univ (b • u) s = b • sectionAt univ u (s/b) := by
  have h (p : E) : b • p ∈ sectionAt univ (b • u) s ↔ p ∈ sectionAt univ u (s/b) := by
    simp only [sectionAt,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,real_inner_smul_left,sub_mul,
      le_div_iff₀ hb,mul_comm b]
  ext p
  constructor
  · intro hp
    refine ⟨b⁻¹ • p,(h _).mp ?_,smul_inv_smul₀ hb.ne' p⟩
    rwa [smul_inv_smul₀ hb.ne']
  rintro ⟨q,hq,rfl⟩
  exact (h q).mpr hq

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def EntirePotential.PinchedAt (u : EntirePotential μ) (D ε : ℝ) : Prop :=
  ∀ S, MeasurableSet S →
    ENNReal.ofReal D * (ENNReal.ofReal (1-ε) * singularRadialMeasure μ S) ≤ u.ν S ∧
    u.ν S ≤ ENNReal.ofReal D * (ENNReal.ofReal (1+ε) * singularRadialMeasure μ S)

theorem normalize_density [μ.IsAddHaarMeasure] {D ε b : ℝ} (hb : 0 < b)
    (hd : b^Module.finrank ℝ E = D) {u : EntirePotential μ} (hu : u.PinchedAt D ε) :
    ∃ v : EntirePotential μ, v.Pinched ε ∧ u.f = b • v.f := by
  have hp : 0 < D := hd ▸ pow_pos hb _
  let f := b⁻¹ • u.f
  let ν := (ENNReal.ofReal D)⁻¹ • u.ν
  have hf : u.f = b • f := (smul_inv_smul₀ hb.ne' u.f).symm
  have hv (S : Set E) : ENNReal.ofReal D * ν S = u.ν S := by
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul]
  have hc : ConvexOn ℝ univ f := u.convex.smul (inv_pos.mpr hb).le
  have hm (S : Set E) (hS : MeasurableSet S) : ν S = μ (slopeImage univ f S) := by
    have h := hv S
    rw [u.mass _ hS,hf,scaled_support_image hb,μ.addHaar_smul_of_nonneg hb.le,hd] at h
    exact le_antisymm
      ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.le)
      ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.ge)
  let v : EntirePotential μ := ⟨f,ν,hc,fun y => mul_nonneg (inv_pos.mpr hb).le (u.nonneg y),
    by simp [f,u.zero],hm⟩
  refine ⟨v,?_,hf⟩
  intro S hS
  have h := hu S hS
  rw [← hv S] at h
  exact ⟨(ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.1,
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp h.2⟩

end P21481
