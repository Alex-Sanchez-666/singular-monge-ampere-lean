import P21481.NormalCollapse
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {d : ℕ}

def rankSublevel (C : Set E) (F : E → E) := {z ∈ C | ‖F z‖ < 1}

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_short (hd : 0 < d)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z) (hy : y ∈ C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • y ∈ rankSublevel C F := by
  have h : ContinuousAt (fun t : ℝ => ‖t^d • F y‖) 0 := by fun_prop
  have hl := h.continuousWithinAt (s := Ioi (0:ℝ))
  filter_upwards [self_mem_nhdsWithin,hl.eventually
    (gt_mem_nhds (show ‖(0:ℝ)^d • F y‖ < 1 by simp [hd.ne']))] with t ht hn
  change 0 < t at ht
  refine ⟨hC y hy t ht,?_⟩
  rw [hF y hy t ht]
  exact hn

omit [FiniteDimensional ℝ E] in
theorem rankSublevel_normals (hd : 0 < d)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z) :
    outerNormals (rankSublevel C F) 0 = outerNormals C 0 := by
  ext x
  constructor
  · intro hx z hz
    obtain ⟨r,hr,hrz⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (rankSublevel_short hd hC hF hz)).exists
    have hl := hx _ hrz
    rw [sub_zero,real_inner_smul_right] at hl
    rw [sub_zero]
    exact nonpos_of_mul_nonpos_right hl (show 0 < r from hr)
  exact fun hx z hz => hx z hz.1
end P21481
