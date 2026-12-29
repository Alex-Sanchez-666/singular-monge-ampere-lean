import P21481.ConeCorrection
import P21481.FiberStop
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

theorem stop_correction {n : ℕ} {M : ℝ} (hM : 0 < M) (s : FiberStop q M n)
    (hu : ContinuousOn u (closedBall (0:E) q.R)) (b : ℝ) :
    Nonempty (ConeCorrection (q.p n).v q.k s.e b (8*b*M*d)
      {z | q.L n (q.a n + z) ∈ sectionAt (closedBall (0:E) q.R) u (q.t n*s.v)}) := by
  let K := sectionAt (closedBall (0:E) q.R) u (q.t n*s.v)
  let H := (q.L n) ⁻¹' K
  have hv : 1 ≤ s.v := by linarith [s.height]
  have hk : IsCompact K := sectionAt_isCompact q.radius
    (mul_pos (q.heights n).1 (zero_lt_one.trans_le hv)).le (Subset.refl _) hu
  have hh : IsCompact H := (q.L n).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hk
  have hc : Convex ℝ H := (sectionAt_convex _ _ _).linear_preimage (q.L n).toLinearMap
  refine cone_correction_exists _ q.rankLt s.short b ?_ ?_ ?_ hM s.bound
  · exact (Homeomorph.addLeft (q.a n)).isCompact_preimage.mpr hh
  · intro x hx y hy a c ha hc' he
    change q.a n + (a • x + c • y) ∈ H
    have ht := hc (show q.a n + x ∈ H from hx) (show q.a n + y ∈ H from hy) ha hc' he
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul] at ht
  intro z hz
  apply sectionAt_mono (le_mul_of_one_le_right (q.heights n).1.le hv)
  exact q.innerBall n (by simpa [mem_closedBall,dist_eq_norm] using hz)
end P21481
