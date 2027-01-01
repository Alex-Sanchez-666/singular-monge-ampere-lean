import P21481.PlaneOdeMono
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
open Filter Topology Set
namespace P21481

theorem plane_ode_log_bounds {J a : ℝ → ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt J (a t) t) (hj : Tendsto J atTop atTop)
    (ha : ∀ᶠ t in atTop, 0 < a t)
    (hc : ∀ᶠ t in atTop, 3/2*J t ≤ t*a t ∧ t*a t ≤ 3*J t) :
    ∀ᶠ t in atTop, 1 ≤ a t ∧ Real.log (a t) ≤ 3*Real.log t := by
  have h := (eventually_gt_atTop (0:ℝ)).and ((hj.eventually (eventually_gt_atTop 0)).and
    (hd.and hc))
  have h1 : ∃ b, MonotoneOn (fun t => Real.log (J t) - 3/2*Real.log t) (Ici b) := by
    apply plane_ode_mono
    filter_upwards [h] with t ht
    obtain ⟨ht,hj',hd',hl,_⟩ := ht
    refine ⟨_,(hd'.log hj'.ne').sub ((Real.hasDerivAt_log ht.ne').const_mul (3/2)),?_⟩
    rw [sub_nonneg,← div_eq_mul_inv,div_le_div_iff₀ ht hj']
    linarith
  have h2 : ∃ b, MonotoneOn (fun t => 3*Real.log t - Real.log (J t)) (Ici b) := by
    apply plane_ode_mono
    filter_upwards [h] with t ht
    obtain ⟨ht,hj',hd',_,hu⟩ := ht
    refine ⟨_,((Real.hasDerivAt_log ht.ne').const_mul 3).sub (hd'.log hj'.ne'),?_⟩
    rw [sub_nonneg,← div_eq_mul_inv,div_le_div_iff₀ hj' ht]
    linarith
  obtain ⟨b,hb⟩ := h1
  obtain ⟨r,hr⟩ := h2
  filter_upwards [h,ha,eventually_ge_atTop b,eventually_ge_atTop r,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      (3*Real.log b-2*Real.log (J b))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      (Real.log 3+Real.log (J r)-3*Real.log r))] with t hh hA htb htr h3 h4
  obtain ⟨ht,hJ,_,hl,hu⟩ := hh
  have hlo := hb (mem_Ici.mpr (le_refl b)) (mem_Ici.mpr htb) htb
  have hup := hr (mem_Ici.mpr (le_refl r)) (mem_Ici.mpr htr) htr
  dsimp only at hlo hup
  have h5 := Real.log_le_log hJ (show J t ≤ t*a t by linarith)
  have h6 := Real.log_le_log (mul_pos ht hA) hu
  rw [Real.log_mul ht.ne' hA.ne'] at h5 h6
  rw [Real.log_mul (by norm_num) hJ.ne'] at h6
  constructor
  · apply (Real.log_le_log_iff one_pos hA).mp
    rw [Real.log_one]
    linarith
  linarith
end P21481
