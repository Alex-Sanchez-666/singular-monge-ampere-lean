import P21481.NormalizedAlternatives
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)]

theorem critical_growth_excludes_fast {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) {A ε : ℝ}
    (h : ∀ x, f x ≤ A * ‖x‖^(1+1/(Module.finrank ℝ E:ℝ))) :
    ¬ FastAlternative f ε := by
  rintro ⟨k,hk,_,_,_,hl,_,_⟩
  let d := Module.finrank ℝ E
  let q := 1+(d:ℝ)⁻¹
  have hq : q < 1+1/(k.val:ℝ) := by
    have hkd : (k.val:ℝ) < d := by unfold d; exact_mod_cast k.isLt
    have hk' : 0 < (k.val:ℝ) := by exact_mod_cast hk
    unfold q
    have hi := one_div_lt_one_div_of_lt hk' hkd
    rw [one_div,one_div] at hi
    rw [one_div]
    linarith
  obtain ⟨p,hp,hp'⟩ := exists_between hq
  obtain ⟨R,hr,hr',hr''⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((hl.eventually (lt_mem_nhds hp')).and
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_gt_atTop A)))).exists
  have hr0 := zero_lt_one.trans hr
  obtain ⟨x,hx,hm⟩ := scaled_sphere_maximizer (continuousOn_univ.mp
    (hc.continuousOn isOpen_univ)) R
  have he : ‖R • x‖ = R := by rw [norm_smul,Real.norm_of_nonneg hr0.le,hx,mul_one]
  have hb := h (R • x)
  rw [he,hm hr0,one_div] at hb
  change p < Real.log (sphereMaximum f R) / Real.log R at hr'
  rw [lt_div_iff₀ (Real.log_pos hr)] at hr'
  have hm' : 0 < sphereMaximum f R := by
    have hx0 := hn (R • x)
    rw [hm hr0] at hx0
    refine hx0.lt_of_ne ?_
    intro heq
    rw [← heq,Real.log_zero] at hr'
    have hpos : 0 < q := by unfold q; positivity
    exact (mul_pos (hpos.trans hp) (Real.log_pos hr)).not_ge hr'.le
  have hrp := Real.rpow_pos_of_pos hr0 p
  rw [← Real.log_rpow hr0,Real.log_lt_log_iff hrp hm'] at hr'
  change A < R^(p-q) at hr''
  rw [Real.rpow_sub hr0,lt_div_iff₀ (Real.rpow_pos_of_pos hr0 q)] at hr''
  exact hr''.not_ge (hr'.le.trans hb)

end P21481
