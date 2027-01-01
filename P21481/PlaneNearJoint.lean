import P21481.PlaneNearApprox
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_near_joint (h : PlaneCoordinates U X Y T) (y : ℝ) (hy : 0 < y) (p : ℝ) :
    ContinuousAt (Function.uncurry (planeNearFlux T)) (y,p) := by
  have ht (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => T z.2 (f z)) :=
    h.continuous.comp (continuous_snd.prodMk hf)
  have hh (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      ContinuousAt (fun z : ℝ × ℝ => Real.arsinh (T z.2 (f z)/z.1) -
        (T z.2 (f z)-T z.2 0)/z.1) (y,p) :=
    (Real.continuous_arsinh.continuousAt.comp
      ((ht f hf).continuousAt.div continuousAt_fst hy.ne')).sub
      (((ht f hf).sub (ht _ continuous_const)).continuousAt.div continuousAt_fst hy.ne')
  exact ((hh _ continuous_fst).add (hh _ continuous_fst.neg)).div_const 2

end
end P21481
