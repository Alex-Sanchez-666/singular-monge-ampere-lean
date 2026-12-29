import P21481.ShortLifts
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

structure StripData (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (M : ℝ) (K : Set E) where
  p : E
  r : Fin d → E
  long : ∀ i : Fin d, k ≤ i.val → ⟪v i,p⟫ = 0
  lift : ∀ i : Fin d, k ≤ i.val → ∀ w ∈ shortSpace v k, ⟪w,r i⟫ = ⟪w,v i⟫
  support : ∀ x ∈ K, ⟪x,p⟫ ≤ M
  width : ∀ x ∈ K, ∀ i : Fin d, k ≤ i.val → |⟪x,r i⟫| ≤ M - ⟪x,p⟫

theorem strip_data [FiniteDimensional ℝ E] (v : OrthonormalBasis (Fin d) ℝ E) (hk : k < d)
    {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hz : (0:E) ∈ K)
    {m : ℝ} (hm : 0 < m) (hb : ∀ w ∈ shortSpace v k, w ∈ K → ‖w‖ ≤ m) :
    Nonempty (StripData v k (2*m*(2*d+1)) K) := by
  let a : Fin d := ⟨k,hk⟩
  obtain ⟨r,s,hr,hs,hr',hs'⟩ := short_lifts v a hK hc hz hm hb
  let p := ∑ i ∈ Finset.Ici a, (r i + s i)
  have H (x : E) (_hx : x ∈ K) :
      ∑ i ∈ Finset.Ici a, (4*m - (⟪x,r i⟫ + ⟪x,s i⟫)) ≤ 4*m*d - ⟪x,p⟫ := by
    unfold p
    rw [inner_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Fin.card_Ici]
    simp_rw [inner_add_right]
    have ht : ((d-a.val : ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d a.val
    linarith [mul_le_mul_of_nonneg_left ht hm.le]
  have hpos (x : E) (hx : x ∈ K) (i : Fin d) (hi : i ∈ Finset.Ici a) :
      0 ≤ 4*m - (⟪x,r i⟫ + ⟪x,s i⟫) := by linarith [hr' x hx i hi,hs' x hx i hi]
  refine ⟨⟨p,r,?_,fun i hi => hr i (Finset.mem_Ici.mpr (show a ≤ i from hi)),?_,?_⟩⟩
  · intro j hj
    unfold p
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hj' : v j ∈ shortSpace v a.val := short_axis_mem v hj
    rw [inner_add_right,hr i hi _ hj',hs i hi _ hj',inner_neg_right,add_neg_cancel]
  · intro x hx
    have hh := (Finset.sum_nonneg (hpos x hx)).trans (H x hx)
    linarith
  intro x hx i hi
  have hi' : i ∈ Finset.Ici a := Finset.mem_Ici.mpr (show a ≤ i from hi)
  have hh := (Finset.single_le_sum (hpos x hx) hi').trans (H x hx)
  have ht := (Finset.sum_nonneg (hpos x hx)).trans (H x hx)
  exact abs_le.mpr ⟨by linarith [hs' x hx i hi'],by linarith [hr' x hx i hi']⟩
end P21481
