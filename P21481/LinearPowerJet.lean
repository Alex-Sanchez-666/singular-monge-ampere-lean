import P21481.PolarLaplacian
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem linear_power_jet (p x v : E) (n : ℕ) :
    lineFirst (fun y => ⟪p,y⟫ ^ n) x v = n * ⟪p,x⟫ ^ (n-1) * ⟪p,v⟫ ∧
    lineSecond (fun y => ⟪p,y⟫ ^ n) x v =
      (n:ℝ)*(n-1)*⟪p,x⟫ ^ (n-2)*⟪p,v⟫^2 := by
  let g (t : ℝ) := ⟪p,x⟫ + t*⟪p,v⟫
  have hg (t : ℝ) : HasDerivAt g ⟪p,v⟫ t := by
    simpa [g] using (((hasDerivAt_id' t).mul_const ⟪p,v⟫).const_add ⟪p,x⟫)
  have hj : CurveJet (fun t => g t ^ n) (fun t => n * g t ^ (n-1) * ⟪p,v⟫)
      ((n:ℝ)*(n-1)*⟪p,x⟫ ^ (n-2)*⟪p,v⟫^2) := by
    refine ⟨Eventually.of_forall fun t => (hg t).pow n,?_⟩
    have h := (((hg 0).pow (n-1)).const_mul (n:ℝ)).mul_const ⟪p,v⟫
    convert h using 1
    cases n with
    | zero => simp
    | succ k => simp [g]; ring
  have hc : ContDiffAt ℝ 2 (fun y : E => ⟪p,y⟫ ^ n) x := ((innerSL ℝ p).contDiff.contDiffAt).pow n
  have h := curveJet_unique (curve_line_jet_two hc v) hj (Eventually.of_forall fun t => by
    simp [g,inner_add_right,real_inner_smul_right])
  simpa only [lineFirst,lineSecond,g,zero_smul,add_zero,zero_mul] using h
end P21481
