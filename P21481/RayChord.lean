import P21481.RayStrict
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayMono_chord {m n : ℕ} (hm : n < m) {x : E}
    (hx : x = 0 ∨ 0 < ⟪e,x⟫) (hy : y = 0 ∨ 0 < ⟪e,y⟫) (hne : x ≠ y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1)
    (hz : 0 < ⟪e,s • x + t • y⟫) :
    rayMono e m n (s • x + t • y) < s*rayMono e m n x + t*rayMono e m n y := by
  let z := s • x + t • y
  have hz' : s • (x-z) + t • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hst,one_smul]
    exact sub_self _
  have hx' : x ≠ z := by
    intro he
    rw [he,sub_self,smul_zero,zero_add] at hz'
    exact hne (he.trans (sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left ht.ne')).symm)
  have hy' : y ≠ z := by
    intro he
    rw [he,sub_self,smul_zero,add_zero] at hz'
    exact hne ((sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left hs.ne')).trans he.symm)
  let L := rayMono e m n z • rayLog e m n z
  have hL : s * L (x-z) + t * L (y-z) = 0 := by
    simpa only [map_add,map_smul,smul_eq_mul,map_zero] using congrArg L hz'
  have h := add_lt_add (mul_lt_mul_of_pos_left (rayMono_strict hm hz hx hx') hs)
    (mul_lt_mul_of_pos_left (rayMono_strict hm hz hy hy') ht)
  change rayMono e m n z < _
  change s * (rayMono e m n z + L (x-z)) + t * (rayMono e m n z + L (y-z)) < _ at h
  linarith only [h,hL,congrArg (fun w : ℝ => w * rayMono e m n z) hst]
end P21481
