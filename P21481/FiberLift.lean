import Mathlib.Analysis.LocallyConvex.Separation
import P21481.ShortSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Lift a unit functional on a bounded fiber to a supporting functional
on the full body. Separating at twice the fiber radius leaves strict room. -/
theorem fiber_lift {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : (0:E) ∈ K) (F : Submodule ℝ E) {M : ℝ} (hm : 0 < M)
    (hb : ∀ w ∈ F, w ∈ K → ‖w‖ ≤ M) {f : E} (hf : f ∈ F) (hu : ‖f‖ = 1) :
    ∃ r : E, (∀ w ∈ F, ⟪w,r⟫ = ⟪w,f⟫) ∧ ∀ y ∈ K, ⟪y,r⟫ ≤ 2*M := by
  let H := {x : E | x ∈ F ∧ ⟪x,f⟫ = 2*M}
  have hcl : IsClosed H := F.closed_of_finiteDimensional.inter
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hcv : Convex ℝ H := by
    intro x hx y hy a b _ _ hab
    refine ⟨F.add_mem (F.smul_mem a hx.1) (F.smul_mem b hy.1),?_⟩
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hx.2,hy.2,
      ← add_mul,hab,one_mul]
  have hdis : Disjoint K H := by
    rw [disjoint_left]
    intro x hx h
    have ht := real_inner_le_norm x f
    rw [h.2,hu,mul_one] at ht
    linarith [hb x h.1 hx]
  obtain ⟨g,a,b,ha,hab,hg⟩ := geometric_hahn_banach_compact_closed hc hk hcv hcl hdis
  have ha0 : 0 < a := by simpa using ha 0 hz
  have hff : ⟪f,f⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have he : (2*M) • f ∈ H := ⟨F.smul_mem _ hf,by rw [real_inner_smul_left,hff,mul_one]⟩
  have hp := hg _ he
  rw [map_smul,smul_eq_mul] at hp
  have hgf : 0 < g f := pos_of_mul_pos_right (by linarith : 0 < 2*M*g f) (by positivity)
  have hker (z : E) (hz : z ∈ F) (hfz : ⟪z,f⟫ = 0) : g z = 0 := by
    by_contra h
    let c := -(2*M*g f)/(g z)
    have he' : (2*M) • f + c • z ∈ H := by
      refine ⟨F.add_mem he.1 (F.smul_mem _ hz),?_⟩
      rw [inner_add_left,he.2,real_inner_smul_left,hfz,mul_zero,add_zero]
    have hh := hg _ he'
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show c*g z = -(2*M*g f) from
      div_mul_cancel₀ _ h] at hh
    linarith
  let r := (InnerProductSpace.toDual ℝ E).symm g
  have hr (x : E) : ⟪x,r⟫ = g x := by
    rw [real_inner_comm r x,InnerProductSpace.toDual_symm_apply]
  refine ⟨(g f)⁻¹ • r,?_,?_⟩
  · intro w hw
    have hh := hker (w - ⟪w,f⟫ • f) (F.sub_mem hw (F.smul_mem _ hf))
      (by rw [inner_sub_left,real_inner_smul_left,hff,mul_one,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
    rw [real_inner_smul_right,hr,hh,mul_comm ⟪w,f⟫,inv_mul_cancel_left₀ hgf.ne']
  intro y hy
  rw [real_inner_smul_right,hr,inv_mul_le_iff₀ hgf]
  linarith [ha y hy]
end P21481
