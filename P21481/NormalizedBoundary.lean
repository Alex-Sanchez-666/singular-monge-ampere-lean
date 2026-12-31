import P21481.ZeroBoundaryConvex
import P21481.GradientSlope
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem normalized_boundary {S : Set E} {v : E → ℝ} (ho : IsOpen S)
    (hv : ZeroBoundaryConvex S v) (L : E ≃ₗ[ℝ] E) (x : E) {t : ℝ} (ht : 0 < t) :
    let D := (fun y => L (y-x)) '' S
    IsOpen D ∧ ZeroBoundaryConvex D (fun z => v (x + L.symm z) / t) := by
  intro D
  let F := fun z => x + L.symm z
  have he : D = F ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change x + L.symm (L (y-x)) ∈ S
      rwa [L.symm_apply_apply,add_comm x,sub_add_cancel]
    intro hz
    exact ⟨F z,hz,by simp [F]⟩
  have hf : Continuous F := continuous_const.add L.symm.toContinuousLinearEquiv.continuous
  have hd : IsOpen D := he.symm ▸ ho.preimage hf
  have hm : MapsTo F D S := fun z hz => (show z ∈ F ⁻¹' S by rwa [← he])
  have hc := hm.closure hf
  have ha (z w : E) (a b : ℝ) (h : a+b = 1) :
      F (a • z + b • w) = a • F z + b • F w := by
    simp only [F,map_add,map_smul,smul_add]
    rw [add_add_add_comm,← add_smul,h,one_smul]
  have hv' : ZeroBoundaryConvex D (fun z => v (F z)) := by
    refine ⟨⟨?_,?_⟩,hv.2.1.comp hf.continuousOn hc,?_⟩
    · intro z hz w hw a b ha' hb h
      rw [he,mem_preimage,ha z w a b h]
      exact hv.1.1 (hm hz) (hm hw) ha' hb h
    · intro z hz w hw a b ha' hb h
      change v (F _) ≤ _
      rw [ha z w a b h]
      exact hv.1.2 (hm hz) (hm hw) ha' hb h
    intro z hz
    rw [frontier,hd.interior_eq] at hz
    apply hv.2.2
    rw [frontier,ho.interior_eq]
    exact ⟨hc hz.1,fun h => hz.2 (he.symm ▸ (show z ∈ F ⁻¹' S from h))⟩
  exact ⟨hd,by simpa only [div_eq_inv_mul,F] using hv'.mul (inv_pos.mpr ht).le⟩

end P21481
