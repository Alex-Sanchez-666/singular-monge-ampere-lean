import P21481.ContactRigidity
import P21481.Support
open Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Separate the strict epigraph from the graph of a restricted supporting
plane. Finiteness on the whole space makes the epigraph open. -/
theorem restricted_slope_split {v : E → ℝ} {X : Set E} {y z : E}
    (hv : ConvexOn ℝ univ v) (hX : Convex ℝ X)
    (hy : y ∈ closure X) (hz : z ∈ slopes (closure X) v y) :
    ∃ w ∈ slopes univ v y, ∃ n ∈ outerNormals X y, z = w + n := by
  let A := fun x => v y + ⟪z,x-y⟫
  let S : Set (E × ℝ) := {p | p.1 ∈ univ ∧ v p.1 < p.2}
  let T : Set (E × ℝ) := {p | p.1 ∈ closure X ∧ p.2 = A p.1}
  have ho : IsOpen S := by
    have h := continuousOn_univ.mp (hv.continuousOn isOpen_univ)
    simpa only [S,mem_univ,true_and,Function.comp_def] using isOpen_lt (h.comp continuous_fst) continuous_snd
  have ht : Convex ℝ T := by
    intro p hp q hq a b ha hb hab
    refine ⟨hX.closure hp.1 hq.1 ha hb hab,?_⟩
    change a * p.2 + b * q.2 = A (a • p.1 + b • q.1)
    rw [hp.2,hq.2]
    simp only [A,inner_sub_right,inner_add_right,real_inner_smul_right]
    linarith [congrArg (fun t : ℝ => t * (v y - ⟪z,y⟫)) hab]
  have hd : Disjoint S T := by
    rw [disjoint_left]
    intro p hs h
    exact hs.2.not_ge (h.2.trans_le (hz p.1 h.1))
  obtain ⟨f,r,hf,hf'⟩ := geometric_hahn_banach_open hv.convex_strict_epigraph ho ht hd
  let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let b : ℝ := -f (0,1)
  have hs (x : E) (t : ℝ) : f (x,t) = g x - t*b := by
    have e : (x,t) = (x,0) + t • ((0:E),(1:ℝ)) := by ext <;> simp
    rw [e,map_add,map_smul]
    simp [g,b,sub_eq_add_neg]
  have hT (x : E) (hx : x ∈ closure X) : r ≤ g x - A x * b := by
    rw [← hs]
    exact hf' (x,A x) ⟨hx,rfl⟩
  have hy' := hT y hy
  simp only [A,sub_self,inner_zero_right,add_zero] at hy'
  have hb : 0 < b := by
    have h := hf (y,v y+1) ⟨mem_univ _,by simp⟩
    rw [hs] at h
    linarith
  have hS (x : E) : g x - v x * b ≤ r := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    have h := hf (x,v x + ε/b) ⟨mem_univ _,lt_add_of_pos_right _ (div_pos hε hb)⟩
    rw [hs,add_mul,div_mul_cancel₀ _ hb.ne'] at h
    linarith
  let w := (InnerProductSpace.toDual ℝ E).symm (b⁻¹ • g)
  have hw (x : E) : b * ⟪w,x-y⟫ = g x - g y := by
    unfold w
    rw [InnerProductSpace.toDual_symm_apply]
    change b * (b⁻¹ * g (x-y)) = _
    rw [← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,map_sub]
  refine ⟨w,?_,z-w,?_,by abel⟩
  · intro x _
    apply (mul_le_mul_iff_right₀ hb).mp
    rw [mul_add,hw]
    linarith [hS x]
  · intro x hx
    have h := hT x (subset_closure hx)
    unfold A at h
    rw [inner_sub_left]
    apply (mul_le_mul_iff_right₀ hb).mp
    rw [mul_sub,hw,mul_zero]
    linarith [hS y]

theorem contact_sum_proved {u : E → ℝ} {X : Set E}
    (hc : ConvexOn ℝ (ball (0:E) 1) u) (hX : Convex ℝ X) : ContactSum X u :=
  fun _ hy _ hz => restricted_slope_split (dual_convex hc) hX hy hz
end P21481
