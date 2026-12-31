import P21481.ContactTube
import P21481.FlatProjection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {m y z x : E} {s a r : ℝ}

noncomputable def flatTube (K : Submodule ℝ E) (z : E) (a s : ℝ) : Set E :=
  contactTube K ((s/(2*a)) • z) s (a/s)

theorem flat_tube_projection (K : Submodule ℝ E) (ha : 0 < a) (hs : 0 < s)
    (hz : ∀ w : K, ‖w‖ ≤ 2*a → z + (w:E) ∈ outerNormals X m)
    (hx : x ∈ flatTube K z a s) (hy : y ∈ X) (hm : 0 ≤ ⟪x,y-m⟫) :
    a * ‖K.orthogonalProjectionOnto (y-m)‖ ≤ s * ‖y-m‖ := by
  obtain ⟨b,hb,v,hv,he⟩ := contactTube_coordinates hx
  rw [smul_smul,show 2*(a/s)*(s/(2*a)) = 1 by field_simp,one_smul] at he
  let w : K := (a/s) • v
  have hw : ‖w‖ ≤ a := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a/s)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a/s)).trans_eq (div_mul_cancel₀ _ hs.ne')
  apply flat_projection_bound K ha (z := z+(w:E)) _ hy _ hm
  · intro t ht
    rw [add_assoc]
    exact hz (w+t) ((norm_add_le _ _).trans (by linarith))
  rw [he,add_assoc,show (w:E) = (a/s) • (v:E) from rfl,add_sub_cancel_right]
  exact mem_closedBall_zero_iff.mp hb
end P21481
