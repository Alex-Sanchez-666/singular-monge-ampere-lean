import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem convex_family_bound (F : ℕ → E → ℝ) (hc : ∀ i, ConvexOn ℝ univ (F i))
    (hb : ∀ x, BddAbove (range fun i => F i x)) (K : Set E) (hk : IsCompact K) :
    ∃ M > (0:ℝ), ∀ i, ∀ x ∈ K, F i x ≤ M := by
  let G := fun x => ⨆ i, F i x
  have hle (i : ℕ) (x : E) : F i x ≤ G x := le_ciSup (hb x) i
  have hconv : ConvexOn ℝ univ G := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb' he
    apply ciSup_le
    intro i
    exact ((hc i).2 hx hy ha hb' he).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hle i x) ha)
        (mul_le_mul_of_nonneg_left (hle i y) hb'))
  have hcont : Continuous G := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  obtain ⟨M,hM,hm⟩ := (hk.image hcont).isBounded.exists_pos_norm_le
  refine ⟨M,hM,fun i x hx => (hle i x).trans ?_⟩
  exact (le_abs_self _).trans (hm _ (mem_image_of_mem G hx))

end P21481
