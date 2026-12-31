import P21481.GaugeFiniteConjugate
import P21481.HomogeneousBallOfWeightedVariance
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- Mathlib assigns zero outside the effective domain. Every estimate
below uses a witness that the ray actually meets the convex body. -/
def gaugeDomain (K : Set E) := {x | ∃ t : ℝ, 0 < t ∧ x ∈ t • K}

theorem gauge_domain_subset (K : Set E) : K ⊆ gaugeDomain K :=
  fun _ hx => ⟨1,one_pos,by rwa [one_smul]⟩

theorem gauge_domain_approx {x : E} (hx : x ∈ gaugeDomain K)
    {s : ℝ} (hs : gauge K x < s) : ∃ r : ℝ, 0 < r ∧ r < s ∧ x ∈ r • K := by
  rw [gauge_def] at hs
  obtain ⟨r,⟨hr,hm⟩,hl⟩ := exists_lt_of_csInf_lt hx hs
  exact ⟨r,hr,hl,hm⟩

theorem gauge_domain_mem (hc : Convex ℝ K) (h0 : 0 ∈ K) {x : E}
    (hx : x ∈ gaugeDomain K) {s : ℝ} (hs : gauge K x < s) : x ∈ s • K := by
  obtain ⟨r,hr,hl,hm⟩ := gauge_domain_approx hx hs
  have he : s = r + (s-r) := by ring
  rw [he,hc.add_smul hr.le (sub_nonneg.mpr hl.le)]
  exact (add_zero x) ▸ (add_mem_add hm (show (0:E) ∈ (s-r) • K from ⟨0,h0,smul_zero _⟩))

theorem gauge_domain_convex (hc : Convex ℝ K) : Convex ℝ (gaugeDomain K) := by
  rintro x ⟨r,hr,hx⟩ y ⟨s,hs,hy⟩ a b ha hb hab
  have hp : 0 < a*r + b*s := by
    rcases ha.eq_or_lt with h|h
    · have : b = 1 := by linarith
      simpa [← h,this] using hs
    exact add_pos_of_pos_of_nonneg (mul_pos h hr) (mul_nonneg hb hs.le)
  refine ⟨_,hp,?_⟩
  rw [hc.add_smul (mul_nonneg ha hr.le) (mul_nonneg hb hs.le),← smul_smul,← smul_smul]
  exact add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)

theorem gauge_convex_on_domain (hc : Convex ℝ K) (h0 : 0 ∈ K) :
    ConvexOn ℝ (gaugeDomain K) (gauge K) := by
  refine ⟨gauge_domain_convex hc,?_⟩
  intro x hx y hy a b ha hb hab
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := gauge_domain_mem hc h0 hx (lt_add_of_pos_right _ hε)
  have hn := gauge_domain_mem hc h0 hy (lt_add_of_pos_right _ hε)
  have hr : a • x + b • y ∈ a • ((gauge K x + ε) • K) + b • ((gauge K y + ε) • K) :=
    add_mem_add (smul_mem_smul_set hm) (smul_mem_smul_set hn)
  have h1 := mul_nonneg ha (add_nonneg (gauge_nonneg (s := K) x) hε.le)
  have h2 := mul_nonneg hb (add_nonneg (gauge_nonneg (s := K) y) hε.le)
  rw [smul_smul,smul_smul,← hc.add_smul h1 h2] at hr
  apply (gauge_le_of_mem (add_nonneg h1 h2) hr).trans
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t*ε) hab]

end P21481
