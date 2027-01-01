import P21481.PlaneRectangle
import P21481.PlaneDivergence
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def PlaneEquation (c : ℝ) (B Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ y > 0, ∀ p, DifferentiableAt ℝ (B p) y ∧
    HasDerivAt (deriv (B p)) (-c * deriv (Q y) p) y ∧
    DifferentiableAt ℝ (fun x => B x y) p ∧ DifferentiableAt ℝ (Q y) p

def PlaneBoxIntegrable (c P : ℝ) (B Q : ℝ → ℝ → ℝ) (a b u v : ℝ) : Prop :=
  let μ := (volume.restrict (Icc a b)).prod (volume.restrict (Icc u v))
  Integrable (Function.uncurry (fun y p => deriv (planeFlux c P B p) y)) μ ∧
  Integrable (Function.uncurry (fun y p => deriv (planeSide c P B Q y) p)) μ

theorem plane_green_box {c P a b u v : ℝ} (hc : 0 < c) (hp : 1 < P)
    (ha : 0 < a) (hab : a ≤ b) (huv : u ≤ v)
    {B Q : ℝ → ℝ → ℝ} (he : PlaneEquation c B Q)
    (hi : PlaneBoxIntegrable c P B Q a b u v) :
    c * (∫ y in Icc a b, ∫ p in Icc u v, planeSource c P B Q y p) =
      (∫ p in Icc u v, planeFlux c P B p b - planeFlux c P B p a) +
      ∫ y in Icc a b, planeSide c P B Q y v - planeSide c P B Q y u := by
  have hd (y : ℝ) (hy : y ∈ Icc a b) (p : ℝ) :=
    let h := he y (ha.trans_le hy.1) p
    plane_divergence hc hp (ha.trans_le hy.1) p h.1 h.2.1 h.2.2.1 h.2.2.2
  refine Eq.trans ?_ (plane_rectangle hab huv (V:=planeFlux c P B) (H:=planeSide c P B Q)
    (fun p _ y hy => (hd y hy p).1.hasDerivAt)
    (fun y hy p _ => (hd y hy p).2.1.hasDerivAt) hi.1 hi.2)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => (hd y hy p).2.2.symm)

end
end P21481
