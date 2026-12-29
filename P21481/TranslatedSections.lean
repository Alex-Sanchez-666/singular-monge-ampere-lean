import P21481.SectionBlowup
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

theorem translated_sections (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {R : ℝ} (hr : 0 < R) (hD : closedBall (0:E) R ⊆ D) {M : ℝ} (hm : 0 < M) :
    ∃ c : E, ∃ δ > 0, ∀ t ∈ Ioc 0 δ, ∀ w : E, ‖w‖ ≤ M →
      t • (c+w) ∈ sectionAt (closedBall (0:E) R) u t := by
  obtain ⟨r,h,_,H⟩ := radial_section_width ho hc hu hn hma
  let a := min 1 (r/R)
  have ha : 0 < a := lt_min one_pos (div_pos h hr)
  have ha1 : a ≤ 1 := min_le_left _ _
  have har : a * R ≤ r := (le_div_iff₀ hr).mp (min_le_right _ _)
  obtain ⟨c,δ,hδ,Hδ⟩ := H (M/a) (div_pos hm ha)
  refine ⟨a • c,δ,hδ,?_⟩
  intro t ht w hw z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  have haz : a • z ∈ closedBall (0:E) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hz' ha.le).trans har
  have hw' : ‖a⁻¹ • w‖ ≤ M/a := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hi := (Hδ (a*t) ⟨mul_pos ha ht.1,(mul_le_of_le_one_left ht.1.le ha1).trans ht.2⟩).1
    _ hw' _ haz
  rw [mul_comm a t,mul_smul,smul_add,smul_inv_smul₀ ha.ne',real_inner_smul_right] at hi
  have hz0 := hD (mem_closedBall_self hr.le)
  have he := hc.2 (hD hz) hz0 ha.le (sub_nonneg.mpr ha1) (show a + (1-a) = 1 by ring)
  simp only [smul_zero,add_zero,hu,smul_eq_mul,mul_zero] at he
  apply le_of_mul_le_mul_left _ ha
  linarith
end P21481
