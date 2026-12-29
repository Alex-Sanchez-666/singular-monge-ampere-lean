import P21481.ConvexSupport
import Mathlib.Analysis.Convex.Topology
open scoped Pointwise
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem support_fraction (μ : Measure E) [μ.IsAddHaarMeasure]
    {X : Set E} (ho : IsOpen X) (hc : Convex ℝ X) {z : E} (hz : z ∈ closure X)
    {a r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (r^Module.finrank ℝ E) * μ (X ∩ ball z a) ≤ μ (X ∩ ball z (a*r)) := by
  let S := X ∩ ball z a
  let A := (fun x => x + -((1-r) • z)) ⁻¹' (r • S)
  have hA : A ⊆ X ∩ ball z (a*r) := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_smul_set.mp (show x + -((1-r) • z) ∈ r • S from hx)
    have he : x = r • y + (1-r) • z := by rw [h]; abel
    rw [he]
    refine ⟨interior_subset (hc.combo_interior_closure_mem_interior
      (ho.interior_eq.symm ▸ hy.1) hz hr (sub_nonneg.mpr hr') (by ring)),?_⟩
    rw [mem_ball,dist_eq_norm,show r • y + (1-r) • z - z = r • (y-z) by
      rw [sub_smul,one_smul,smul_sub]; abel,norm_smul,Real.norm_of_nonneg hr.le,mul_comm a]
    apply mul_lt_mul_of_pos_left _ hr
    exact (show ‖y-z‖ < a by simpa [dist_eq_norm] using hy.2)
  have ht := measure_mono (μ:=μ) hA
  unfold A at ht
  rw [measure_preimage_add_right,μ.addHaar_smul_of_nonneg hr.le] at ht
  exact ht

theorem support_ball_lower {X : Set E} (ho : IsOpen X) (hc : Convex ℝ X)
    {z : E} (hz : z ∈ closure X) {a : ℝ} (ha : 0 < a)
    {P : Measure E} {p : E → ℝ} (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c*r^Module.finrank ℝ E) ≤ P (ball z (a*r)) := by
  obtain ⟨b,_,hb0,_,H⟩ := hb (a+‖z‖) (by positivity)
  let S := X ∩ ball z a
  have hs : S.Nonempty := by
    obtain ⟨x,hx,hxz⟩ := Metric.mem_closure_iff.mp hz a ha
    exact ⟨x,hx,by rw [mem_ball,dist_comm]; exact hxz⟩
  have hh : μ S ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right)
  have hv : 0 < μ.real S := ENNReal.toReal_pos ((ho.inter isOpen_ball).measure_pos μ hs).ne' hh
  refine ⟨b*μ.real S,mul_pos hb0 hv,?_⟩
  intro r hr hr'
  let A := X ∩ ball z (a*r)
  have hm : MeasurableSet A := (ho.inter isOpen_ball).measurableSet
  have h1 : ENNReal.ofReal b * μ A ≤ P A := by
    rw [hlaw,withDensity_apply _ hm,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae H] with y hy h
    apply ENNReal.ofReal_le_ofReal
    apply (h ⟨hy.1,?_⟩).1
    rw [mem_ball]
    have h2 := mem_ball.mp hy.2
    linarith [dist_triangle y z 0,dist_zero_right z,mul_le_of_le_one_right ha.le hr']
  apply le_trans _ (h1.trans (measure_mono inter_subset_right))
  apply le_trans _ (mul_le_mul_of_nonneg_left (support_fraction μ ho hc hz hr hr' (a:=a)) bot_le)
  rw [mul_right_comm b,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hb0.le,
    measureReal_def,ENNReal.ofReal_toReal hh,mul_assoc]
end P21481
