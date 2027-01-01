import P21481.PlaneAxisQuadratic
open MeasureTheory Filter Topology
namespace P21481

theorem plane_moment_continuous {q : ℝ → ℝ} (hq : Continuous q)
    {M : ℝ} (hm : 0 < M) (hg : ∀ p, |q p| ≤ M*(1+|p|)^2) :
    Continuous (fun P : ℝ => planeA q (max 1 P)) := by
  let L := fun P : ℝ => max 1 P
  have hl (P) : 1 ≤ L P := le_max_left _ _
  have hp (P) := zero_lt_one.trans_le (hl P)
  have hc : Continuous L := continuous_const.max continuous_id'
  let F := fun P p => deriv (planeK ((L P)^2)) p * q p
  have he (P p) : F P p = -3*(L P)^2*p/(2*Real.sqrt (p^2+(L P)^2)^5)*q p := by
    unfold F
    rw [(planeK_dp (pow_pos (hp P) 2) p).deriv]
  change Continuous (fun P => -(∫ p, F P p))
  apply Continuous.neg
  apply continuous_iff_continuousAt.mpr
  intro P
  let B := 24*(L P+1)^2
  have hb : 0 < B := by have := hp P; unfold B; positivity
  refine continuousAt_of_dominated (F := F) ?_ ?_ ((planeWeight_mass one_pos).1.const_mul (2*B*M)) ?_
  · apply Eventually.of_forall
    intro R
    have h : Continuous (F R) := by
      rw [show F R = _ from funext (he R)]
      have := hp R
      fun_prop (disch := first | positivity | intro x; positivity)
    exact h.aestronglyMeasurable
  · filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show L P < L P+1 by linarith))] with R hR
    apply Eventually.of_forall
    intro p
    have hd : |deriv (planeK ((L R)^2)) p| ≤ B/(1+|p|)^4 := by
      apply (planeK_dp_decay (hp R) p).trans
      have hr := hp R
      have h1 := hl R
      unfold B
      gcongr
    unfold F
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul hd (hg p) (abs_nonneg _) (by positivity)).trans
    unfold planeWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound one_pos p) (by positivity : 0 ≤ 1+|p|))
      (by positivity : 0 ≤ 2*B*M))
    exact le_of_eq (by field_simp)
  apply Eventually.of_forall
  intro p
  simp_rw [he]
  have := hp P
  fun_prop (disch := positivity)
end P21481
