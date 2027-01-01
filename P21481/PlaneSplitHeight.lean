import P21481.PlaneLowScale
open Filter Topology
namespace P21481
noncomputable section

def planeSplitHeight (P : ℝ) := P * Real.sqrt P

theorem plane_split_height {c : ℝ} (hc : 0 < c) {P : ℝ} (hp : 1 ≤ P)
    (hc' : (4*c)^2 ≤ P) :
    0 < planeSplitHeight P ∧ (planeSplitHeight P)^2 = P^3 ∧
    Real.sqrt (4*c*planeSplitHeight P) ≤ P := by
  have hp' := zero_lt_one.trans_le hp
  unfold planeSplitHeight
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt hp'.le]
    ring
  have h : 4*c ≤ Real.sqrt P := (Real.le_sqrt (by positivity) hp'.le).mpr hc'
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp'.le,?_⟩
  calc
    _ ≤ Real.sqrt P * (P*Real.sqrt P) := by gcongr
    _ = P*(Real.sqrt P)^2 := by ring
    _ = P^2 := by rw [Real.sq_sqrt hp'.le,pow_two]

theorem plane_moment_scale {A : ℝ → ℝ}
    (ha : ∀ᶠ p in atTop, 0 < A p)
    (hg : Tendsto (fun p => Real.log (A p)/Real.log p) atTop (𝓝 0)) :
    ∀ᶠ p in atTop, 1 ≤ (A p)^8*p ∧ p*A p ≤ planeSplitHeight p := by
  filter_upwards [ha,eventually_gt_atTop 1,
    hg.eventually (lt_mem_nhds (show -(1:ℝ)/8 < 0 by norm_num)),
    hg.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with p ha' hp hl hu
  have hp' := zero_lt_one.trans hp
  have h1 := (lt_div_iff₀ (Real.log_pos hp)).mp hl
  have h2 := (div_lt_iff₀ (Real.log_pos hp)).mp hu
  constructor
  · apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_one,Real.log_mul (by positivity) hp'.ne',Real.log_pow]
    norm_num
    linarith
  unfold planeSplitHeight
  apply mul_le_mul_of_nonneg_left _ hp'.le
  apply (Real.log_le_log_iff ha' (by positivity)).mp
  rw [Real.log_sqrt hp'.le]
  linarith
end
end P21481
