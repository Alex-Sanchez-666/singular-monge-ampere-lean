import P21481.NormalMass
import P21481.Restriction
import P21481.Support
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem entire_slope_ball {u : E → ℝ} {a : E} (hc : ConvexOn ℝ univ u)
    (hu : u 0 = 0) (hi : closedBall a 1 ⊆ sectionAt univ u 1) :
    ball a (1/2) ⊆ slopeImage univ u (ball 0 3) := by
  rw [← slopeImage_closedBall_restrict hc (subset_univ (closedBall (0:E) 3)) (Subset.refl _)]
  exact normal_mass_slope_ball (isCompact_closedBall _ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _)) (mem_closedBall_self (by norm_num))
    hu (fun _ hy z _ => hi hy z trivial)

theorem entire_mass_bounds (T L B : E ≃ₗ[ℝ] E) {s t M c C : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hM : 0 < M)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) (hBT : ∀ x : E, B (T x) = s • x)
    {u : E → ℝ} {a : E} (hc : ConvexOn ℝ univ u) (hn : ∀ z, 0 ≤ u z) (hu0 : u 0 = 0)
    (hi : closedBall a 1 ⊆ L ⁻¹' sectionAt univ u t)
    (ho : L ⁻¹' sectionAt univ u t ⊆ closedBall (0:E) M)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 3 →
      ENNReal.ofReal c * singularRadialMeasure μ (T '' ball (0:E) r) ≤
      μ (slopeImage univ u (T '' ball 0 r)) ∧
      μ (slopeImage univ u (T '' ball 0 r)) ≤
        ENNReal.ofReal C * singularRadialMeasure μ (T '' ball (0:E) r)) :
    let P := ENNReal.ofReal s * angularMoment μ (B:E →ₗ[ℝ] E)
    ENNReal.ofReal c * (ENNReal.ofReal (1/(M+1)) * P) ≤
      ENNReal.ofReal (volumeFactor L) * μ (closedBall (0:E) M) ∧
    ENNReal.ofReal (volumeFactor L) * μ (ball (0:E) (1/2)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal 3 * P) := by
  let f := fun x => u (T x) / t
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ b d hb hd he
    unfold f
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_div_assoc,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (hc.2 (mem_univ _) (mem_univ _) hb hd he) ht.le
  have he := sectionAt_coord_change T L ht hpair univ u 1
  rw [mul_one,preimage_univ] at he
  rw [← he] at hi ho
  have hp : 0 < 1/(M+1) := by positivity
  have hr : 1/(M+1) ≤ 3 := (div_le_iff₀ (by positivity : 0 < M+1)).mpr (by linarith)
  have hsmall := slopeImage_small_ball (u:=f) (fun z _ => div_nonneg (hn _) ht.le)
    (subset_univ _) hM ho
  have hlarge := entire_slope_ball hf (by simp [f,hu0]) hi
  have h1 := (normalized_ball_comparison μ T L B ht hs hp hpair hBT (hb _ hp hr)).1
  have h2 := (normalized_ball_comparison μ T L B ht hs (by norm_num : (0:ℝ) < 3)
    hpair hBT (hb 3 (by norm_num) le_rfl)).2
  simp only [preimage_univ] at h1 h2
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left (measure_mono hsmall) bot_le),?_⟩
  rw [← μ.addHaar_ball_center a (1/2)]
  exact (mul_le_mul_of_nonneg_left (measure_mono hlarge) bot_le).trans h2
end P21481
