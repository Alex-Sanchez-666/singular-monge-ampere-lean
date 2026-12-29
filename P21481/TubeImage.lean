import P21481.RankComparison
import P21481.ShortTail
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  {u : E → ℝ} (q : SectionBlowup u d)

theorem tube_image (hu : ContinuousOn u (closedBall (0:E) q.R))
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℝ, 1 ≤ v → ∀ r : ℝ, 0 < r →
      r*(M*v^(1/((d+1:ℕ):ℝ))) < v → ∀ᶠ n in atTop,
      ∀ T : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪q.L n y,T x⟫ = q.t n * ⟪y,x⟫) →
      rankSlopes q n T (r • (ball (0:E) 1 \ shortTail (q.p n).v q.k
        (v^(1/((d+1:ℕ):ℝ))/v))) ⊆ blowupSection q n v := by
  obtain ⟨M,hM,H⟩ := tube_slopes q hu hn
  refine ⟨M,hM,?_⟩
  intro v hv r hr hs
  filter_upwards [H v hv r hr hs] with n h
  intro T hp
  rintro y ⟨z,hz,hy⟩
  obtain ⟨x,⟨hx,hG⟩,rfl⟩ := mem_smul_set.mp hz
  rw [mem_ball,dist_zero_right] at hx
  apply h T hp x hx.le _ ((slopes_coord_change T (q.L n) (q.heights n).1 hp).mp hy)
  intro i hi
  exact le_of_not_gt (fun hh => hG ⟨hx,i,hi,hh⟩)
end P21481
