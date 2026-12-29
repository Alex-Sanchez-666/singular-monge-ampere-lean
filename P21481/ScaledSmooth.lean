import P21481.ScaledGradient
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

theorem smooth_gradient_at {f : E → ℝ} (h : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (gradient f) w :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
    w (h.fderiv_right (m:=∞) (by simp))

theorem scaledGradient_smooth {l : ℕ} (hl : 2 ≤ l) (b : ℝ) {R P q : E → ℝ}
    (hR : ContDiffAt ℝ ∞ R w) (hP : ContDiffAt ℝ ∞ P w)
    (hq : ContDiffAt ℝ ∞ q w) (hp : 0 < q w) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ (scaledGradientModel l b R P q) (w,t) := by
  have h1 : ContDiffAt ℝ ∞ (@Prod.fst E ℝ) (w,t) := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (@Prod.snd E ℝ) (w,t) := contDiffAt_snd
  have h3 := (edgeTail_data hl b).1.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hr := (smooth_gradient_at hR).comp (f:=Prod.fst) (w,t) h1
  have hs := (smooth_gradient_at hP).comp (f:=Prod.fst) (w,t) h1
  have hu := (smooth_gradient_at hq).comp (f:=Prod.fst) (w,t) h1
  have hv := h3.comp (f:=Prod.snd) (w,t) h2
  have hf : ContDiffAt ℝ ∞ (fun z => P z*(1/2)*(q z)^(b-1)) w :=
    (hP.mul contDiffAt_const).mul (hq.rpow_const_of_ne hp.ne')
  exact (h2.smul (hr.sub (hv.smul hs))).add ((hf.comp (f:=Prod.fst) (w,t) h1).smul hu)

theorem scaledGradient_boundary (l : ℕ) (b : ℝ) (R : E → ℝ) {q : E → ℝ}
    (hw : q w = 1) :
    scaledGradientModel l b R (fun z => (q z)^(-b)) q (w,0) = (1/2:ℝ) • gradient q w := by
  simp [scaledGradientModel,hw]
end P21481
