import P21481.PlaneRowJoint
import P21481.PlaneQJoint
import P21481.PlaneAverageJoint
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_fluxes_joint {c P y : ℝ} (hc : 0 < c) (hp : 1 < P)
    (h : PlaneCoordinates U X Y T) (hu : Continuous U) (he : PlaneHessian c X Y)
    (ha : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    (hy : 0 < y) (p : ℝ) :
    let B := planeAverage (planeLegendre U T)
    let Q := planeQ T
    ContinuousAt (fun z : ℝ × ℝ => deriv (planeFlux c P B z.2) z.1) (y,p) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (planeSide c P B Q z.1) z.2) (y,p) := by
  let B := planeAverage (planeLegendre U T)
  let Q := planeQ T
  obtain ⟨h0,h1,h2⟩ := plane_row_joint hc hp hy p
  obtain ⟨q,dq⟩ := plane_Q_joint h he ha hy p
  obtain ⟨b,db⟩ := plane_average_joint h hu
  have eq : PlaneEquation c B Q := plane_transformed_equation h he
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (y,p), 0 < z.1 := continuousAt_fst.eventually (lt_mem_nhds hy)
  have hs : ContinuousAt (fun z : ℝ × ℝ => deriv (planeSide c P B Q z.1) z.2) (y,p) := by
    have hf : ContinuousAt (fun z : ℝ × ℝ =>
        c * ((deriv (planeRow c P z.1) z.2 * Q z.1 z.2 +
        planeRow c P z.1 z.2 * deriv (Q z.1) z.2) -
        (deriv (deriv (planeRow c P z.1)) z.2 * B z.2 z.1 +
        deriv (planeRow c P z.1) z.2 * deriv (fun x => B x z.1) z.2)/z.1)) (y,p) :=
      continuousAt_const.mul (((h1.mul q).add (h0.mul dq)).sub
        (((h2.mul b.continuousAt).add (h1.mul db.continuousAt)).div continuousAt_fst hy.ne'))
    apply hf.congr
    filter_upwards [hpos] with z hz
    obtain ⟨_,_,hx,hq⟩ := eq z.1 hz z.2
    obtain ⟨_,_,h3,h4⟩ := planeTest_partials hc hp hz z.2
    exact (((h3.hasDerivAt.mul hq.hasDerivAt).sub
      ((h4.hasDerivAt.mul hx.hasDerivAt).div_const z.1)).const_mul c).deriv.symm
  refine ⟨?_,hs⟩
  have src : ContinuousAt (fun z : ℝ × ℝ => planeSource c P B Q z.1 z.2) (y,p) :=
    h1.mul (q.sub (db.continuousAt.div continuousAt_fst hy.ne'))
  apply (((continuousAt_const (y:=c)).mul src).sub hs).congr
  filter_upwards [hpos] with z hz
  obtain ⟨hb,hd,hx,hq⟩ := eq z.1 hz z.2
  exact (eq_sub_of_add_eq (plane_divergence hc hp hz z.2 hb hd hx hq).2.2).symm

end
end P21481
