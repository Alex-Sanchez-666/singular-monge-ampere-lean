import P21481.PlaneCoordinates
import P21481.PlaneEnvelopeSlope
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_legendre_support (h : PlaneCoordinates U X Y T) (p y x t : ℝ) :
    p*x - U (x,t) ≤ planeLegendre U T p y - Y (T p y,y)*(t-y) := by
  have he := h.support (T p y) y x t
  rw [h.inverse] at he
  unfold planeLegendre
  linarith only [he]

theorem plane_legendre_sup (h : PlaneCoordinates U X Y T) (p y : ℝ) :
    IsGreatest (Set.range (fun x => p*x - U (x,y))) (planeLegendre U T p y) := by
  refine ⟨⟨T p y,rfl⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  simpa only [sub_self,mul_zero,sub_zero] using plane_legendre_support h p y x y

theorem plane_legendre_dp (h : PlaneCoordinates U X Y T) (p y : ℝ) :
    HasDerivAt (fun q => planeLegendre U T q y) (T p y) p := by
  have hc : Continuous (fun q => T q y) :=
    h.continuous.comp (continuous_id'.prodMk continuous_const)
  refine plane_envelope_slope (g:=fun q => T q y) hc.continuousAt ?_
  intro t
  have h1 := (plane_legendre_sup h t y).2 (mem_range_self (f:=fun x => t*x - U (x,y)) (T p y))
  have h2 := (plane_legendre_sup h p y).2 (mem_range_self (f:=fun x => p*x - U (x,y)) (T t y))
  unfold planeLegendre at *
  constructor <;> linarith only [h1,h2]

theorem plane_legendre_dy (h : PlaneCoordinates U X Y T) (p y : ℝ) :
    HasDerivAt (planeLegendre U T p) (-Y (T p y,y)) y := by
  have hc : Continuous (fun t => T p t) :=
    h.continuous.comp (continuous_const.prodMk continuous_id')
  have hv : Continuous (fun t => Y (T p t,t)) := h.vertical.comp (hc.prodMk continuous_id')
  have hh : HasDerivAt (fun t => -planeLegendre U T p t) (Y (T p y,y)) y := by
    refine plane_envelope_slope (g:=fun t => Y (T p t,t)) hv.continuousAt ?_
    intro t
    have h1 := plane_legendre_support h p y (T p t) t
    have h2 := plane_legendre_support h p t (T p y) y
    unfold planeLegendre at *
    constructor <;> linarith only [h1,h2]
  simpa only [Pi.neg_def,neg_neg] using hh.neg

end
end P21481
