import P21481.LongSection
import P21481.ScaledRadius
import P21481.TubeSupport
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {d : ℕ} [NeZero d] (q : SectionBlowup u d)

/-- The threshold index may depend on v but is independent of the direction. -/
theorem dilated_tube_support (hu : ContinuousOn u (closedBall (0:E) q.R))
    (hn : ∀ z ∈ closedBall (0:E) q.R, 0 ≤ u z) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : ℝ, 1 ≤ v → ∀ᶠ n in atTop,
      ∀ x : E, ‖x‖ ≤ 1 →
      (∀ i : Fin d, q.k ≤ i.val → |⟪(q.p n).v i,x⟫| ≤ v^(1/((d+1:ℕ):ℝ))/v) →
      ∀ y ∈ (q.L n) ⁻¹' sectionAt (closedBall (0:E) q.R) u (v*q.t n),
        |⟪x,y⟫| ≤ M*v^(1/((d+1:ℕ):ℝ)) := by
  obtain ⟨C,hC,H⟩ := long_section_bound q hu hn
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨d*(C+2*d),by positivity,?_⟩
  intro v hv
  have hvp := zero_lt_one.trans_le hv
  filter_upwards [H v hv] with n h
  intro x hx hs y hy
  apply (tube_support (q.p n).v q.k (by positivity) (by positivity) (by positivity)
    hx (scaled_section_radius q hn hv n hy) hs (h y hy)).trans
  exact le_of_eq (by field_simp)
end P21481
