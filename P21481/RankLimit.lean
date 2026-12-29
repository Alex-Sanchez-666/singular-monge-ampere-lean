import P21481.RankSublevel
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {d : ℕ}
omit [FiniteDimensional ℝ E] in
theorem rankLimit_normal (hd : 0 < d)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hm : ∀ y ∈ C, ∀ z ∈ C, ⟪F y - F z,y-z⟫ ≥ 0)
    {u : ℕ → E} (hu : ∀ n, u n ∈ C)
    (hz : Tendsto u atTop (𝓝 0)) (hx : Tendsto (F ∘ u) atTop (𝓝 x)) :
    x ∈ outerNormals C 0 := by
  intro z h
  rw [sub_zero]
  have hle : ∀ r : ℝ, 0 < r → ⟪x,z⟫ ≤ r^d * ⟪F z,z⟫ := by
    intro r hr
    have hl : 0 ≤ ⟪x - F (r • z), (0:E) - r • z⟫ :=
      ge_of_tendsto ((hx.sub tendsto_const_nhds).inner (hz.sub tendsto_const_nhds))
        (Eventually.of_forall fun n => hm _ (hu n) _ (hC z h r hr))
    rw [zero_sub,inner_neg_right,real_inner_smul_right,inner_sub_left,
      hF z h r hr,real_inner_smul_left] at hl
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (neg_nonneg.mp hl) hr)
  have ht : Continuous (fun r : ℝ => r^d * ⟪F z,z⟫) := by fun_prop
  have hi : ⟪x,z⟫ ≤ (0:ℝ)^d * ⟪F z,z⟫ :=
    ge_of_tendsto (ht.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))).tendsto
      (eventually_mem_nhdsWithin.mono fun r hr => hle r hr)
  simpa [hd.ne'] using hi
end P21481
