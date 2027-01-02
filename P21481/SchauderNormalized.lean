import P21481.SchauderKernelFamily
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schNormalized_L1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} {A D : ℝ} (ha : 0 < A)
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : ∀ x, 0 ≤ g x)
    (hm : (∫ x, f x ∂μ) = 1) (hn : (∫ x, g x ∂μ) = 1) :
    A * (∫ x, |f x - g x| ∂μ) ≤ 2 * (∫ x, |A * f x - D * g x| ∂μ) := by
  have hi := hf.const_mul A
  have hj := hg.const_mul D
  have hij : Integrable (fun x => |A*f x-D*g x|) μ := (hi.sub hj).abs
  have h : |A-D| ≤ ∫ x, |A * f x - D * g x| ∂μ := by
    have he : (∫ x, A * f x - D * g x ∂μ) = A-D := by
      rw [integral_sub hi hj,integral_const_mul,integral_const_mul,hm,hn,mul_one,mul_one]
    exact (congrArg abs he.symm).trans_le abs_integral_le_integral_abs
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, |A*f x-D*g x| + |A-D| * g x ∂μ := by
      apply integral_mono ((hf.sub hg).abs.const_mul A)
        (hij.add (hg.const_mul _))
      intro x
      change A * |f x - g x| ≤ _
      rw [show A * |f x - g x| = |A * (f x-g x)| by rw [abs_mul,abs_of_pos ha],
        show A * (f x-g x) = A*f x-D*g x + (D-A)*g x by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_sub_comm D,abs_of_nonneg (hp x)]; rfl)
    _ ≤ _ := by
      rw [integral_add hij (hg.const_mul |A-D|),integral_const_mul,hn,mul_one,two_mul]
      linarith only [h]

end P21481
