import P21481.UnitMollifier
import P21481.AngularLaplacianPair
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)

noncomputable def ringBump : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem ring_bump_one : ringBump 1 = 1 :=
  ringBump.one_of_mem_closedBall (mem_closedBall_self ringBump.rIn_pos.le)

theorem ring_bump_zero {t : ℝ} (h : t ≤ 1/2 ∨ 2 ≤ t) : ringBump t = 0 := by
  apply ringBump.zero_of_le_dist
  change (1:ℝ)/2 ≤ dist t 1
  rw [Real.dist_eq]
  rcases h with h|h
  · linarith [neg_le_abs (t-1)]
  linarith [le_abs_self (t-1)]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem ring_bump_near_zero :
    ∀ᶠ x : E in 𝓝 0, ringBump ‖x‖ = 0 := by
  filter_upwards [ball_mem_nhds (0:E) (show (0:ℝ)<1/2 by norm_num)] with x hx
  rw [mem_ball,dist_zero_right] at hx
  exact ring_bump_zero (.inl hx.le)

theorem ring_supported {f : E → ℝ} (h : ∀ x, ringBump ‖x‖ = 0 → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 2)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun ht => hx (h x (ring_bump_zero (.inr ht.le)))

omit [FiniteDimensional ℝ E] in
theorem ring_cut_smooth {v : E → ℝ} (hv : ContDiffOn ℝ 2 v ({0}ᶜ : Set E)) :
    ContDiff ℝ 2 (fun x => ringBump ‖x‖ * v x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ring_bump_near_zero (E:=E)] with y hy
    simp [hy]
  exact (ringBump.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
    (hv.contDiffAt (isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set E) from hx)))
end P21481
