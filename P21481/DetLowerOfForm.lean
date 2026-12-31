import P21481.SpectralBounds
import P21481.JacobianSmooth
import P21481.RankDet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_lower_of_form {A : E →L[ℝ] E} (hs : A.toLinearMap.IsSymmetric)
    {m : ℝ} (hm : 0 < m) (hl : ∀ w, m*‖w‖^2 ≤ ⟪A w,w⟫) :
    m^Module.finrank ℝ E ≤ A.det := by
  have hn (w : E) := (show 0 ≤ m*‖w‖^2 by positivity).trans (hl w)
  rw [(spectral_bounds hs hn le_rfl).1]
  let b := hs.eigenvectorBasis rfl
  have he (i) : A (b i) = (hs.eigenvalues rfl i : ℝ) • b i := hs.apply_eigenvectorBasis rfl i
  have h (i) : m ≤ hs.eigenvalues rfl i := by
    have hh := hl (b i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one,mul_one] at hh
    exact hh
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => m)
    (g := hs.eigenvalues rfl) (fun _ _ => hm.le) (fun i _ => h i))

end P21481
