import P21481.PlaneOdeMono
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
open Filter Topology Set
namespace P21481

theorem plane_ode_divergence {J a : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ t in atTop, HasDerivAt J (a t) t)
    (hl : ∀ᶠ t in atTop, c ≤ t*a t) : Tendsto J atTop atTop := by
  have hm : ∃ b, MonotoneOn (fun t => J t-c*Real.log t) (Ici b) := by
    apply plane_ode_mono
    filter_upwards [hd,hl,eventually_gt_atTop 0] with t ht h ht'
    refine ⟨_,ht.sub ((Real.hasDerivAt_log ht'.ne').const_mul c),?_⟩
    rw [sub_nonneg,← div_eq_mul_inv,div_le_iff₀ ht']
    linarith
  obtain ⟨b,hb⟩ := hm
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop b,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((r-J b+c*Real.log b)/c))] with t ht hu
  have h := hb (mem_Ici.mpr (le_refl b)) (mem_Ici.mpr ht) ht
  dsimp only at h
  linarith [(div_le_iff₀ hc).mp hu]
end P21481
