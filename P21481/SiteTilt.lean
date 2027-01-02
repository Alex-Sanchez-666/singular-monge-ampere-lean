import P21481.SiteEnvelope
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable (f : E → ℝ)

noncomputable def siteTilt (t : ℝ) (i : ι) := w i + t * f (p i)

theorem site_tilt_bounds (hf : ∀ y, |f y| ≤ 1) (x : E) (t : ℝ) :
    ‖(siteEnvelope p (siteTilt p w f t) x - siteEnvelope p w x) / t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
  obtain ⟨i,hi⟩ := site_active p w x
  obtain ⟨j,hj⟩ := site_active p (siteTilt p w f t) x
  have h (k : ι) : |t * f (p k)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf _)
  have hu := site_le_envelope p (siteTilt p w f t) x i
  unfold siteTilt at hu hj ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1],
    by linarith [(abs_le.mp (h j)).2,site_le_envelope p w x j]⟩

theorem site_tilt_limit [FiniteDimensional ℝ E] {x : E} (hx : x ∈ ball (0:E) 1)
    (hd : DifferentiableAt ℝ (siteEnvelope p w) x) :
    Tendsto (fun t : ℝ => (siteEnvelope p (siteTilt p w f t) x - siteEnvelope p w x) / t)
      (𝓝[≠] 0) (𝓝 (f (gradient (siteEnvelope p w) x))) := by
  obtain ⟨j,hj⟩ := site_active p w x
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, siteEnvelope p (siteTilt p w f t) x =
      ⟪p i,x⟫ + siteTilt p w f t i → siteEnvelope p w x = ⟪p i,x⟫ + w i := by
    apply eventually_all.mpr
    intro i
    by_cases h : siteEnvelope p w x = ⟪p i,x⟫ + w i
    · exact Eventually.of_forall fun _ _ => h
    have hl := lt_of_le_of_ne (site_le_envelope p w x i) (Ne.symm h)
    have hc (k : ι) : Continuous (fun t => ⟪p k,x⟫ + siteTilt p w f t k) := by
      unfold siteTilt
      fun_prop
    have h0 : ⟪p i,x⟫ + siteTilt p w f 0 i < ⟪p j,x⟫ + siteTilt p w f 0 j := by
      simpa [siteTilt,hj] using hl
    filter_upwards [((hc i).sub (hc j)).continuousAt.eventually (gt_mem_nhds (sub_neg.mpr h0))] with t ht hi
    have hlt : ⟪p i,x⟫ + siteTilt p w f t i < ⟪p j,x⟫ + siteTilt p w f t j := sub_neg.mp ht
    exact False.elim (hlt.not_ge ((site_le_envelope p (siteTilt p w f t) x j).trans_eq hi))
  apply tendsto_const_nhds.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  obtain ⟨i,hi⟩ := site_active p (siteTilt p w f t) x
  have ha := ht i hi
  have hne : t ≠ 0 := hn
  rw [site_gradient p w hx hd ha,hi,ha]
  unfold siteTilt
  field_simp
  ring

end P21481
