import P21481.RayDirection
import P21481.RayScale
import P21481.RayDomain
import P21481.RaySupporting
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayF_preimage {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1)
    {x : E} (hx : x ∉ missingRay e) :
    ∃ z : E, 0 < ⟪e,z⟫ ∧ rayF e a z = x := by
  obtain ⟨y,hy,hf⟩ := ray_direction ha he hx
  have hc : 0 < rayC e a y := mul_pos (by positivity) (rayMono_pos hy _ _)
  let t := (rayC e a y)⁻¹ ^ ((↑(a+3):ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have hp : t^(a+3) = (rayC e a y)⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.mpr hc.le) (by omega)
  refine ⟨t • y,by rw [real_inner_smul_right]; exact mul_pos ht hy,?_⟩
  rw [rayF_scale a ht,hf,hp,inv_smul_smul₀ hc.ne']

theorem rayF_image {a : ℕ} (ha : 0 < a) (he : ‖e‖ = 1) :
    rayF e a '' rayDomain e a = ball (0:E) 1 \ missingRay e := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨mem_ball_zero_iff.mpr hy.2,?_⟩
    rintro ⟨r,hr,heq⟩
    have h := (show 0 < rayH e a y from rayMono_pos hy.1 _ _).trans (rayF_positive a hy.1)
    rw [heq,real_inner_smul_left] at h
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hr hy.1.le)
  rintro ⟨hx,hn⟩
  obtain ⟨z,hz,rfl⟩ := rayF_preimage ha he hn
  exact ⟨z,⟨hz,mem_ball_zero_iff.mp hx⟩,rfl⟩
end P21481
