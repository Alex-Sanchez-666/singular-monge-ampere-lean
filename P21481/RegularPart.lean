import P21481.EdgeTailDerivative
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : Set E} {k : E → ℝ} {w : E}

noncomputable def regularPart (a l : ℕ) (s : ℝ) (q k : E → ℝ) (w : E) :=
  s^a * angularIntegral a k (s • w) + (q w)^(-((a:ℝ)/2)) *
    edgeTail l ((a:ℝ)/2) ((1-s^2*q w)^((l:ℝ)⁻¹))

theorem regularPart_smooth (a : ℕ) {l : ℕ} (hl : 2 ≤ l) {s : ℝ} {q : E → ℝ}
    (ho : IsOpen W) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hk : ContDiffOn ℝ ∞ k W) (hs : s • w ∈ W)
    (hq : ContDiffAt ℝ ∞ q w) (hp : 0 < q w) (hx : s^2*q w ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (regularPart a l s q k) w := by
  have h1 := (angularIntegral_smooth a ho hc h0 hk).contDiffAt (ho.mem_nhds hs)
  have h2 : ContDiffAt ℝ ∞ (fun z : E => s • z) w := by fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun z : E => (1-s^2*q z)^((l:ℝ)⁻¹)) w :=
    (contDiffAt_const.sub (contDiffAt_const.mul hq)).rpow_const_of_ne (sub_pos.mpr hx.2).ne'
  have ht : (1-s^2*q w)^((l:ℝ)⁻¹) ∈ Ioo (-1:ℝ) 1 :=
    ⟨(by norm_num : (-1:ℝ) < 0).trans (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _),
      Real.rpow_lt_one (sub_pos.mpr hx.2).le (sub_lt_self _ hx.1) (by positivity)⟩
  have h4 := (edgeTail_data hl ((a:ℝ)/2)).1.contDiffAt (isOpen_Ioo.mem_nhds ht)
  exact (contDiffAt_const.mul (h1.comp w h2)).add
    ((hq.rpow_const_of_ne hp.ne').mul (h4.comp (f:=fun z => (1-s^2*q z)^((l:ℝ)⁻¹)) (g:=edgeTail l ((a:ℝ)/2)) w h3))
end P21481
