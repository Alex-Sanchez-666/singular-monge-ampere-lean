import P21481.PlaneOdeMono
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology Set
namespace P21481

theorem plane_ode_barrier {f d : ℝ → ℝ} {K : ℝ}
    (hd : ∀ᶠ t in atTop, HasDerivAt f (d t) t)
    (hb : ∀ᶠ t in atTop, |d t| ≤ K*Real.log t/t^2) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  let g := fun t : ℝ => K*((Real.log t+1)/t)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h1 : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [g,add_div] using (hl.add h1).const_mul K
  have he : ∀ᶠ t in atTop, HasDerivAt g (-(K*Real.log t/t^2)) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    apply ((((Real.hasDerivAt_log ht.ne').add_const 1).div
      (hasDerivAt_id' t) ht.ne').const_mul K).congr_deriv
    field_simp
    ring
  have h1 : ∃ b, MonotoneOn (fun t => f t-g t) (Ici b) := by
    apply plane_ode_mono
    filter_upwards [hd,hb,he] with t ht h ht'
    exact ⟨_,ht.sub ht',sub_nonneg.mpr (abs_le.mp h).1⟩
  have h2 : ∃ b, MonotoneOn (fun t => -(f t+g t)) (Ici b) := by
    apply plane_ode_mono
    filter_upwards [hd,hb,he] with t ht h ht'
    exact ⟨_,(ht.add ht').neg,by linarith [(abs_le.mp h).2]⟩
  obtain ⟨b,hb'⟩ := h2
  have hu : ∀ᶠ t in atTop, f t-g t ≤ f b+g b+2 := by
    filter_upwards [eventually_ge_atTop b,hg.eventually
      (lt_mem_nhds (show -(1:ℝ) < 0 by norm_num))] with t ht h
    have hx := hb' (mem_Ici.mpr (le_refl b)) (mem_Ici.mpr ht) ht
    dsimp only at hx
    linarith
  obtain ⟨L,hL⟩ := plane_ode_limit h1 hu
  exact ⟨L,by simpa using hL.add hg⟩
end P21481
