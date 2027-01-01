import P21481.PlaneAsinhJoint
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_Q_joint {c : ℝ} (h : PlaneCoordinates U X Y T)
    (he : PlaneHessian c X Y)
    (ha : ∀ x y : ℝ, y ≠ 0 → ContinuousAt (PlaneXX X) (x,y))
    {y : ℝ} (hy : 0 < y) (p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => planeQ T z.1 z.2) (y,p) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (planeQ T z.1) z.2) (y,p) := by
  obtain ⟨a,b⟩ := plane_asinh_joint h he ha hy.ne' p
  obtain ⟨d,e⟩ := plane_asinh_joint h he ha (neg_ne_zero.mpr hy.ne') p
  let f := fun z : ℝ × ℝ => (-z.1,z.2)
  have hf : ContinuousAt f (y,p) := by unfold f; fun_prop
  refine ⟨(a.add (d.comp (f:=f) (x:=(y,p)) hf)).div_const 2,?_⟩
  apply ((b.add (e.comp (f:=f) (x:=(y,p)) hf)).div_const 2).congr
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (y,p), 0 < z.1 := continuousAt_fst.eventually (lt_mem_nhds hy)
  filter_upwards [hpos] with z hz
  exact ((((plane_schur h he hz.ne' z.2).1.hasDerivAt.add
    (plane_schur h he (neg_ne_zero.mpr hz.ne') z.2).1.hasDerivAt).div_const 2).deriv).symm

end
end P21481
