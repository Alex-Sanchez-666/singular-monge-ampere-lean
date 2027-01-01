import P21481.NormalizedAlternatives
import P21481.NormalizeDensity
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem rescale_principal_frame {b : ℝ} (hb : 0 < b) {L : E ≃ₗ[ℝ] E}
    (p : PrincipalFrame L (Module.finrank ℝ E)) :
    ∃ r : PrincipalFrame (L.trans (LinearEquiv.smulOfNeZero ℝ E b hb.ne'))
      (Module.finrank ℝ E), r.w = p.w := by
  let M := L.trans (LinearEquiv.smulOfNeZero ℝ E b hb.ne')
  have hm (x : E) : M x = b • L x := rfl
  refine ⟨⟨p.v,p.w,fun i => b*p.l i,fun _ _ h => mul_le_mul_of_nonneg_left (p.order h) hb.le,
    fun i => mul_pos hb (p.pos i),?_,?_,?_⟩,rfl⟩
  · intro i
    change M (p.v i) = _
    rw [hm,p.forward,mul_smul]
  · intro i
    change LinearMap.adjoint M.toLinearMap (p.w i) = _
    rw [mul_smul,← p.backward]
    apply ext_inner_right ℝ
    intro x
    rw [LinearMap.adjoint_inner_left,real_inner_smul_left,LinearMap.adjoint_inner_left]
    change ⟪p.w i,M x⟫ = _
    rw [hm,real_inner_smul_right]
    rfl
  · have he : M.toLinearMap = b • L.toLinearMap := rfl
    change volumeFactor M = ∏ i, b*p.l i
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← p.product]
    unfold volumeFactor
    rw [he,LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos hb]

theorem rescale_axes {b : ℝ} (hb : 0 < b) {f : E → ℝ} (k : ℕ)
    (V : Submodule ℝ E)
    (h : ∀ L a, SectionFrames f L a → ∀ p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E),
      ∀ W : Submodule ℝ E,
      Tendsto (fun t => (longPlane (p t).w k).starProjection) atTop (𝓝 W.starProjection) ↔ W = V)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames (b • f) L a)
    (p : ∀ t, PrincipalFrame (L t) (Module.finrank ℝ E)) (W : Submodule ℝ E) :
    Tendsto (fun t => (longPlane (p t).w k).starProjection) atTop (𝓝 W.starProjection) ↔ W = V := by
  let M := fun t => (L (t*b)).trans (LinearEquiv.smulOfNeZero ℝ E b⁻¹ (inv_pos.mpr hb).ne')
  have hg : SectionFrames f M (fun t => a (t*b)) := by
    intro t ht
    have hh := hf _ (mul_pos ht hb)
    rw [scaled_section hb,mul_div_cancel_right₀ _ hb.ne'] at hh
    have he : M t ⁻¹' sectionAt univ f t = L (t*b) ⁻¹' (b • sectionAt univ f t) := by
      ext x
      change b⁻¹ • L (t*b) x ∈ sectionAt univ f t ↔ L (t*b) x ∈ b • sectionAt univ f t
      constructor
      · intro hx
        exact ⟨_,hx,smul_inv_smul₀ hb.ne' _⟩
      intro hx
      obtain ⟨y,hy,hy'⟩ := mem_smul_set.mp hx
      rw [← hy',inv_smul_smul₀ hb.ne']
      exact hy
    rw [he]
    exact hh
  choose r hr using fun t : ℝ => rescale_principal_frame (inv_pos.mpr hb) (p (t*b))
  have ht := h M _ hg r W
  simp_rw [hr] at ht
  constructor
  · intro hlim
    exact ht.mp (hlim.comp (tendsto_id.atTop_mul_const hb))
  intro hW
  have hl := (ht.mpr hW).comp (tendsto_id.atTop_div_const hb)
  refine hl.congr' (Eventually.of_forall fun x => ?_)
  change (longPlane (p (x/b*b)).w k).starProjection = _
  rw [div_mul_cancel₀ _ hb.ne']

end P21481
