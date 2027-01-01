import P21481.MinimalCompactDomain
import P21481.ConeReflection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise

/- Changing the base height contracts a domain about zero.
Minimality makes each such contraction surjective onto the domain. -/
omit [FiniteDimensional ℝ E] in
theorem minimal_domain_cone {X : Type*} {K : Set X} (D : X → Set E)
    {x : X} (hmin : ∀ z ∈ K, D z ⊆ D x → D x ⊆ D z)
    (hc : Convex ℝ (D x)) (hz : (0:E) ∈ D x)
    (hscale : ∀ t : ℝ, ∃ r : ℝ, 1 ≤ r ∧ t ≤ r ∧ ∃ y ∈ K, D y = r⁻¹ • D x) :
    ∀ t : ℝ, 0 < t → ∀ u ∈ D x, t • u ∈ D x := by
  intro t ht u hu
  obtain ⟨r,hr,htr,y,hy,he⟩ := hscale t
  have hr0 := zero_lt_one.trans_le hr
  have hs {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {z : E} (hz' : z ∈ D x) :
      a • z ∈ D x := by
    simpa using hc hz' hz ha (sub_nonneg.mpr ha') (by ring)
  have hsub : D y ⊆ D x := by
    rw [he]
    rintro _ ⟨z,hz',rfl⟩
    exact hs (inv_pos.mpr hr0).le (inv_le_one_of_one_le₀ hr) hz'
  have hi := hmin y hy hsub hu
  rw [he] at hi
  obtain ⟨v,hv,rfl⟩ := hi
  rw [smul_smul,← div_eq_mul_inv]
  exact hs (div_pos ht hr0).le ((div_le_one hr0).mpr htr) hv

end P21481
