import P21481.Extension
import P21481.ConvexSupport
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

omit [FiniteDimensional ℝ E] in
theorem ext_shift (hne : X.Nonempty) (hx : x ∈ extDomain X u) {v : E} {b : ℝ}
    (hb : ∀ z ∈ closure X, ⟪z,v⟫ ≤ b) :
    x+v ∈ extDomain X u ∧ extQuantile X u (x+v) ≤ extQuantile X u x + b := by
  let : Nonempty (closure X) := hne.closure.to_subtype
  have h (z : closure X) : ⟪(z:E),x+v⟫ - dualBall u z ≤ extQuantile X u x + b := by
    rw [inner_add_right]
    linarith [ext_lower hx z.property,hb z z.property]
  refine ⟨⟨extQuantile X u x + b,?_⟩,ciSup_le h⟩
  rintro _ ⟨z,rfl⟩
  exact h z

theorem ext_slopes_in_closure (hne : X.Nonempty) (hX : Convex ℝ X)
    (hx : x ∈ extDomain X u) :
    slopes (extDomain X u) (extQuantile X u) x ⊆ closure X := by
  intro p hp
  by_contra hn
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hX.closure isClosed_closure hn
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (z : E) : ⟪z,v⟫ = f z := by
    rw [real_inner_comm v z,InnerProductSpace.toDual_symm_apply]
  obtain ⟨h,h'⟩ := ext_shift hne hx (v:=v) (b:=b) (fun z hz => (he z).trans_le (hf z hz).le)
  have hk := hp _ h
  rw [add_sub_cancel_left,he] at hk
  linarith

theorem ext_sphere_interior (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hne : X.Nonempty) (hX : Convex ℝ X) (hy : y ∈ closure X)
    (hx : ‖x‖ = 1) (hout : y+x ∉ closure X) : x ∈ interior (extDomain X u) := by
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hX.closure isClosed_closure hout
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (z : E) : ⟪z,v⟫ = f z := by
    rw [real_inner_comm v z,InnerProductSpace.toDual_symm_apply]
  rw [map_add] at hb
  have hp : 0 < ⟪x,v⟫ := by rw [he]; linarith [hf _ hy]
  have hv : v ≠ 0 := fun h => by simp [h] at hp
  let t := ⟪x,v⟫ / ‖v‖^2
  have ht : 0 < t := div_pos hp (pow_pos (norm_pos_iff.mpr hv) _)
  have ht' : t * ‖v‖^2 = ⟪x,v⟫ := div_mul_cancel₀ _ (by positivity)
  have hi : x-t • v ∈ ball (0:E) 1 := by
    rw [mem_ball,dist_zero_right]
    have h := norm_sub_sq_real x (t • v)
    rw [hx,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at h
    nlinarith [congrArg (fun a => t*a) ht',mul_pos ht hp]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_ball.preimage (continuous_id.sub (continuous_const (y:=t • v)))).mem_nhds
    (show x ∈ (fun z => z-t • v) ⁻¹' ball (0:E) 1 from hi)] with z hz
  have hs := ext_shift hne (ball_in_ext X hc (show z-t • v ∈ ball (0:E) 1 from hz))
    (v:=t • v) (b:=t*b) (fun w hw => by
      rw [real_inner_smul_right,he]
      exact mul_le_mul_of_nonneg_left (hf w hw).le ht.le)
  simpa using hs.1
end P21481
