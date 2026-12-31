import P21481.C2HessianForm
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem angular_trace_sum {θ : E} (hθ : ‖θ‖ = 1) (r : ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) :
    let b := stdOrthonormalBasis ℝ E
    let a := fun i => ⟪b i,θ⟫
    let w := fun i => r • (b i - a i • θ)
    (∑ i, (B (w i) (w i) + L (-((2*a i) • w i + (‖b i‖^2-a i^2) • (r • θ))))) =
      r^2 * ((∑ i, B (b i) (b i)) - B θ θ) -
        ((Module.finrank ℝ E:ℝ)-1)*r*L θ := by
  intro b a w
  have he : (∑ i, a i • b i) = θ := b.sum_repr' θ
  have h1 : (∑ i, a i * B θ (b i)) = B θ θ := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (B θ) he
  have h2 : (∑ i, a i * B (b i) θ) = B θ θ := by
    have h := congrArg (fun z => B z θ) he
    simpa only [map_sum,map_smul,smul_apply,sum_apply,smul_eq_mul] using h
  have h3 : (∑ i, a i * L (b i)) = L θ := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L he
  have h4 : (∑ i, a i ^ 2) = 1 := by
    have h := congrArg (fun z => ⟪z,θ⟫) he
    simpa only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq,hθ,one_pow,a,← sq] using h
  calc
    _ = ∑ i, (r^2 * (B (b i) (b i) - a i * B θ (b i) - a i * B (b i) θ + a i^2 * B θ θ)
        - 2*r*(a i * L (b i)) + (3*a i^2-1)*r*L θ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [w,map_neg,map_add,map_sub,map_smul,smul_apply,
        sub_apply,smul_eq_mul,b.orthonormal.1 i]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        h1,h2,h3,h4,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end P21481
