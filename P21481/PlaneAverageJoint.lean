import P21481.PlaneGreenNormalized
import P21481.PlaneKernelUniform
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_average_joint (h : PlaneCoordinates U X Y T) (hu : Continuous U) :
    Continuous (fun z : ℝ × ℝ => planeAverage (planeLegendre U T) z.2 z.1) ∧
    Continuous (fun z : ℝ × ℝ =>
      deriv (fun x => planeAverage (planeLegendre U T) x z.1) z.2) := by
  have ht (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => T z.2 (f z)) :=
    h.continuous.comp (continuous_snd.prodMk hf)
  have hh (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => planeLegendre U T z.2 (f z)) :=
    (continuous_snd.mul (ht f hf)).sub (hu.comp ((ht f hf).prodMk hf))
  have he (y p : ℝ) : deriv (fun x => planeAverage (planeLegendre U T) x y) p =
      (T p y + T p (-y))/2 - T p 0 :=
    ((((plane_legendre_dp h p y).add (plane_legendre_dp h p (-y))).div_const 2).sub
      (plane_legendre_dp h p 0)).deriv
  constructor
  · exact (((hh _ continuous_fst).add (hh _ continuous_fst.neg)).div_const 2).sub
      (hh _ continuous_const)
  simp_rw [he]
  exact (((ht _ continuous_fst).add (ht _ continuous_fst.neg)).div_const 2).sub
    (ht _ continuous_const)

end
end P21481
