import P21481.RankOneDiameterLower
import P21481.PowerUpperOfLog
import P21481.SplitDiameterLogUpper
import P21481.SectionPlaneRotation
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem plane_dyadic_tail {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {x : X}
    {C a : ℝ} (hc : 0 < C) (ha : a < 0) (hl : Tendsto f atTop (𝓝 x))
    (hs : ∀ᶠ t : ℝ in atTop, dist (f t) (f (2*t)) ≤ C*t^a) :
    ∃ D > (0:ℝ), ∀ᶠ t : ℝ in atTop, dist (f t) x ≤ D*t^a := by
  let D := C/(1-2^a)
  have hh : 0 < 1-(2:ℝ)^a := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)
  have hd : 0 < D := div_pos hc hh
  have he : D*(1-2^a) = C := div_mul_cancel₀ _ hh.ne'
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop 0] with t ht ht0
  let s := fun n : ℕ => (2:ℝ)^n*t
  have hm (n : ℕ) : t ≤ s n := le_mul_of_one_le_left ht0.le (one_le_pow₀ (by norm_num))
  have hlim : Tendsto s atTop atTop := by
    apply Tendsto.atTop_mul_const ht0
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨m,hb⟩ := pow_unbounded_of_one_lt b (show (1:ℝ)<2 by norm_num)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hb.le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have hbound (n : ℕ) : dist (f t) (f (s n)) + D*(s n)^a ≤ D*t^a := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hn := ht0.trans_le (hm n)
      have hstep : s (n+1) = 2*s n := by unfold s; rw [pow_succ]; ring
      rw [hstep,Real.mul_rpow (by norm_num) hn.le]
      linarith only [ih,dist_triangle (f t) (f (s n)) (f (2*s n)),hT _ (ht.trans (hm n)),
        congrArg (fun r : ℝ => r*(s n)^a) he]
  apply le_of_tendsto (tendsto_const_nhds.dist (hl.comp hlim))
  exact Eventually.of_forall fun n => (le_add_of_nonneg_right
    (mul_nonneg hd.le (Real.rpow_nonneg (ht0.trans_le (hm n)).le a))).trans (hbound n)
end P21481
