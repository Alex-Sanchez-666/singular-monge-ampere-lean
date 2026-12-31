import P21481.DyadicGauge
import P21481.GaugePowerLevels
import P21481.ProjectedBallOfScalar
import P21481.PhysicalLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Submodule ℝ E}

/-- Full rank lets us read the ball in the original Euclidean metric. -/
theorem physical_round_unit (Q : E →L[ℝ] E) (a : ℝ) (T : W ≃ₗ[ℝ] W)
    (ht : ∀ x, (T (W.orthogonalProjectionOnto x) : E) = a • Q x)
    (B : NonemptyCompacts E)
    (hr : Module.finrank ℝ W = Module.finrank ℝ E)
    {r : ℝ} (hb : (T ∘ W.orthogonalProjectionOnto) '' (B : Set E) = closedBall 0 r)
    (hd : diam (bodyImage (a • Q) B : Set E) = 1) [Nontrivial E] :
    (bodyImage (a • Q) B : Set E) = closedBall 0 (1/2) := by
  have hw : W = ⊤ := Submodule.eq_top_of_finrank_eq hr
  have he : (bodyImage (a • Q) B : Set E) = closedBall 0 r := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have hx' := hb.subset ⟨x,hx,rfl⟩
      change a • Q x ∈ closedBall (0:E) r
      rw [← ht,mem_closedBall_zero_iff]
      exact mem_closedBall_zero_iff.mp hx'
    · intro x hx
      let y : W := ⟨x,by rw [hw]; trivial⟩
      have hy : y ∈ closedBall (0:W) r := mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hx)
      obtain ⟨z,hz,h⟩ := hb.symm.subset hy
      exact ⟨z,hz,(ht z).symm.trans (congrArg (fun u : W => (u:E)) h)⟩
  have hr0 : 0 ≤ r := by
    obtain ⟨x,hx⟩ := (bodyImage (a • Q) B).nonempty
    exact (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (he.subset hx))
  rw [he,diam_closedBall_eq _ hr0] at hd
  rw [he,show r = 1/2 by linarith]

end P21481
