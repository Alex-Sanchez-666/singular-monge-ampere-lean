import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem geometric_window_limit {F : Type*} [MetricSpace F] [CompleteSpace F]
    (f : ℝ → F) {H t C r : ℝ} (hh : 1 < H) (ht : 0 < t)
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℕ, ∀ s ∈ Icc (H^n*t) (H^(n+1)*t), dist (f (H^n*t)) (f s) ≤ C*r^n) :
    ∃ y, Tendsto f atTop (𝓝 y) := by
  have hle (n : ℕ) : H^n*t ≤ H^(n+1)*t := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hh.le) n) hh.le) ht.le
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n => f (H^n*t)) r C hr'
      (fun n => h n _ (right_mem_Icc.mpr (hle n))))
  refine ⟨y,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have hz : Tendsto (fun n : ℕ => C*r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hy _ (half_pos he)).and
    (hz.eventually (gt_mem_nhds (half_pos he))))
  filter_upwards [eventually_ge_atTop (H^N*t)] with s hs
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near ((show (1:ℝ) ≤ H^N from one_le_pow₀ hh.le).trans ((le_div_iff₀ ht).mpr hs)) hh
  have hn' : N ≤ n := by
    by_contra! hlt
    exact hu.not_ge ((pow_le_pow_right₀ hh.le (Nat.succ_le_of_lt hlt)).trans ((le_div_iff₀ ht).mpr hs))
  obtain ⟨ha,hb⟩ := hN n hn'
  have hd := h n s ⟨(le_div_iff₀ ht).mp hn,((div_lt_iff₀ ht).mp hu).le⟩
  exact (dist_triangle (f s) (f (H^n*t)) y).trans_lt (by
    rw [dist_comm (f s)]; exact (add_lt_add (hd.trans_lt hb) ha).trans_eq (add_halves ε))

end P21481
