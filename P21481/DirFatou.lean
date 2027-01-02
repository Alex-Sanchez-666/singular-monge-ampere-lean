import P21481.DirPrimal
import P21481.BoundedFamilyAscoli
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K S : Set E} {h u : E → ℝ} {L : ℝ≥0}

variable [MeasurableSpace E] (ν : Measure E)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem dir_fatou {F : ℕ → E → ℝ} {a : ℝ}
    (hi : ∀ n, Integrable (F n) ν) (hn : ∀ n, ∀ᵐ x ∂ν, 0 ≤ F n x)
    (ha : Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 a))
    (hm : AEStronglyMeasurable h ν) (hp : ∀ᵐ x ∂ν, 0 ≤ h x)
    (hl : ∀ᵐ x ∂ν, ENNReal.ofReal (h x) ≤
      liminf (fun n => ENNReal.ofReal (F n x)) atTop) :
    Integrable h ν ∧ (∫ x, h x ∂ν) ≤ a := by
  have hb : (∫⁻ x, ENNReal.ofReal (h x) ∂ν) ≤ ENNReal.ofReal a := by
    apply (lintegral_mono_ae hl).trans
    refine (lintegral_liminf_le' (μ:=ν) (u:=atTop)
      (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
    exact (ENNReal.tendsto_ofReal ha).liminf_eq.le
  have he : Integrable h ν :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have h0 : 0 ≤ a := ge_of_tendsto ha
    (Eventually.of_forall fun n => integral_nonneg_of_ae (hn n))
  rw [← ofReal_integral_eq_lintegral_ofReal he hp] at hb
  exact ⟨he,(ENNReal.ofReal_le_ofReal_iff h0).mp hb⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem dir_primal_liminf (hk : IsCompact K) {F : ℕ → E → ℝ}
    (hn : ∀ i y, 0 ≤ F i y) (ht : ∀ y, Tendsto (fun i => F i y) atTop (𝓝 (h y)))
    {x : E} (hx : x ∈ K) (M : ℝ) :
    ENNReal.ofReal (dirPrimal K h x + M) ≤
      liminf (fun i => ENNReal.ofReal (dirPrimal K (F i) x + M)) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have ht' : a ≠ ∞ := ne_of_lt (ha.trans ENNReal.ofReal_lt_top)
  have hs : a.toReal - M < dirPrimal K h x := by
    rw [sub_lt_iff_lt_add]
    exact (ENNReal.toReal_lt_of_lt_ofReal ha)
  unfold dirPrimal at hs
  obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup hs
  have he : a ≤ ENNReal.ofReal (⟪x,y⟫ - dirSupport K y - h y + M) := by
    rw [← ENNReal.ofReal_toReal ht']
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu := ENNReal.tendsto_ofReal (((ht y).const_sub (⟪x,y⟫ - dirSupport K y)).add_const M)
  exact he.trans (hu.liminf_eq.ge.trans (liminf_le_liminf
    (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
      (add_le_add_left (dir_plane_le hk (hn n) hx y) M))))
end P21481
