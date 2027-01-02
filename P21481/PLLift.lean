import P21481.BrunnMinkowskiProof
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {D : Set E} {f g h : E → ℝ}

/-- Lift a log-density to a set with ball fibers in the auxiliary dimension. -/
def plLift (D : Set E) (n : ℕ) (f : E → ℝ) : Set (E × (Fin n → ℝ)) :=
  {z | z.1 ∈ D ∧ ‖z.2‖ < 1 + f z.1/n}

omit [NormedSpace ℝ E] in
theorem pl_lift_open (hD : IsOpen D) (hf : Continuous f) (n : ℕ) :
    IsOpen (plLift D n f) :=
  (hD.preimage continuous_fst).inter (isOpen_lt continuous_snd.norm
    (continuous_const.add ((hf.comp continuous_fst).div_const _)))

theorem pl_lift_midpoint (hD : Convex ℝ D)
    (hm : ∀ x ∈ D, ∀ y ∈ D, f x + g y ≤ 2 * h ((1/2:ℝ) • x + (1/2:ℝ) • y))
    {n : ℕ} (hn : 0 < n)
    (x : E × (Fin n → ℝ)) (hx : x ∈ plLift D n f)
    (y : E × (Fin n → ℝ)) (hy : y ∈ plLift D n g) :
    (1/2:ℝ) • x + (1/2:ℝ) • y ∈ plLift D n h := by
  have hpos : 0 < (n:ℝ) := by positivity
  refine ⟨hD hx.1 hy.1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num),?_⟩
  change ‖(1/2:ℝ) • x.2 + (1/2:ℝ) • y.2‖ < 1 + h ((1/2:ℝ) • x.1 + (1/2:ℝ) • y.1)/n
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have ht := div_le_div_of_nonneg_right (hm _ hx.1 _ hy.1) hpos.le
  rw [add_div,mul_div_assoc] at ht
  linarith [hx.2,hy.2]

end P21481
