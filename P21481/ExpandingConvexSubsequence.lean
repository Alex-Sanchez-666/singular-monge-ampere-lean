import P21481.InteriorUnitDifference
import P21481.ConvexLimitExpanding
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


theorem expanding_convex_subsequence (F : ℕ → E → ℝ)
    (hcont : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hb : ∀ R : ℝ, ∃ M > (0:ℝ), ∀ᶠ i in atTop,
      ConvexOn ℝ (ball 0 R) (F i) ∧ ∀ y ∈ ball (0:E) R, F i y ≤ M) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ U : E → ℝ,
      TendstoLocallyUniformly (F ∘ φ) U atTop ∧ ConvexOn ℝ univ U ∧ ∀ x, 0 ≤ U x := by
  have he : Equicontinuous F := by
    intro x
    obtain ⟨M,hm,hu⟩ := hb (‖x‖+3)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hu
    have hs : ball x 3 ⊆ ball (0:E) (‖x‖+3) := by
      intro y hy
      have h := dist_triangle y x 0
      rw [dist_zero_right x] at h
      exact mem_ball.mpr (by linarith [mem_ball.mp hy])
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hi (n : ℕ) : ∀ᶠ y in 𝓝 x, ∀ i < n, dist (F i y) (F i x) < ε := by
      induction n with
      | zero => exact Eventually.of_forall (by simp)
      | succ n ih =>
        filter_upwards [ih,(hcont n).continuousAt.eventually (ball_mem_nhds (F n x) hε)]
          with y hy h
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
        · exact hy i hlt
        exact mem_ball.mp h
    filter_upwards [hi N,ball_mem_nhds x one_pos,ball_mem_nhds x (div_pos hε hm)]
      with y hinit hy hδ
    intro i
    by_cases hi : i < N
    · rw [dist_comm]; exact hinit i hi
    obtain ⟨hc,ht⟩ := hN i (le_of_not_gt hi)
    have hd {v w : E} (hv : dist v x ≤ 1) (hwg : dist w x ≤ 1) := interior_unit_difference (hc.subset hs (convex_ball x 3))
      (hn i) hm (fun w hw => ht w (hs hw)) hv hwg
    have h1 := hd (mem_ball.mp hy).le (show dist x x ≤ 1 by simp)
    have h2 := hd (show dist x x ≤ 1 by simp) (mem_ball.mp hy).le
    rw [dist_comm x y] at h1
    have h := (lt_div_iff₀ hm).mp (mem_ball.mp hδ)
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hbd (x : E) : BddAbove (range fun i => F i x) := by
    obtain ⟨M,_,hu⟩ := hb (‖x‖+1)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hu
    obtain ⟨A,hA⟩ := ((finite_Iio N).image (fun i => F i x)).bddAbove
    refine ⟨max A M,?_⟩
    rintro _ ⟨i,rfl⟩
    rcases lt_or_ge i N with h|h
    · exact le_max_of_le_left (hA ⟨i,h,rfl⟩)
    exact le_max_of_le_right ((hN i h).2 x (by simp))
  obtain ⟨φ,hφ,U,ht⟩ := bounded_family_ascoli F he hn hbd
  have hl (x : E) := ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  refine ⟨φ,hφ,U,ht,convex_limit_expanding hl ?_,fun x =>
    ge_of_tendsto (hl x) (Eventually.of_forall (fun i => hn (φ i) x))⟩
  intro R
  obtain ⟨_,_,hu⟩ := hb R
  exact hφ.tendsto_atTop.eventually (hu.mono (fun _ h => h.1))

end P21481
