import P21481.SumPlaneParts
import P21481.PlaneSpin
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)

noncomputable def spinGap (f : E → ℝ) (t : ℝ) (x : E) :=
  ((∑ i, ∑ j, f (planeSpin b i j t x)) -
    ((1+t^2)*(k:ℝ)^2 - 4*t^2*((k:ℝ)-1))*f x) / (4*t^2)

theorem spinGap_sum (f : E → ℝ) (t : ℝ) (x p : E) (hp : ⟪p,x⟫ = f x) :
    spinGap b f t x = ∑ i, ∑ j, (f (planeSpin b i j t x) - f x -
      ⟪p,planeSpin b i j t x - x⟫) / t^2 / 4 := by
  have he : (∑ i, ∑ j, planeSpin b i j t x) =
      ((1+t^2)*(k:ℝ)^2 - 4*t^2*((k:ℝ)-1)) • x := by
    simp_rw [planeSpin_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.smul_sum]
    rw [sum_planeTurn,sum_planePart]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_zero,add_zero]
    module
  have hu (i j : Fin k) : f (planeSpin b i j t x) - f x -
      ⟪p,planeSpin b i j t x - x⟫ = f (planeSpin b i j t x) - ⟪p,planeSpin b i j t x⟫ := by
    rw [inner_sub_right,hp]
    ring
  unfold spinGap
  simp_rw [hu,← Finset.sum_div,Finset.sum_sub_distrib,← inner_sum]
  rw [he,real_inner_smul_right,hp]
  ring

theorem spinGap_nonneg (K : NonemptyCompacts E) (t : ℝ) (x : E) :
    0 ≤ spinGap b (fun z => bodyGain K z 0) t x := by
  obtain ⟨p,_,he,hs⟩ := support_contact_ray K x
  have hp : p ∈ slopes univ (fun z => bodyGain K z 0) x := by simpa using hs 1 one_pos
  rw [spinGap_sum b _ _ x p ((real_inner_comm _ _).trans he)]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  apply div_nonneg _ (by norm_num)
  apply div_nonneg _ (sq_nonneg t)
  exact sub_nonneg.mpr (le_sub_iff_add_le'.mpr (hp _ (mem_univ _)))

end P21481
