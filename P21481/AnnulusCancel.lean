import P21481.CutoffTrace
import P21481.AnnularFunctional
import P21481.CompactTraceIBP
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "X" => C(sphere (0:E) 1,ℝ)


theorem annulus_extension {A B : X} (h : AngularLaplacianPair A B) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ θ : sphere (0:E) 1, ∀ r : ℝ, 0 < r → f (r • (θ:E)) = ringBump r * A θ) ∧
      f 0 = 0 := by
  obtain ⟨v,hv,ha,_⟩ := h
  refine ⟨_,ring_cut_smooth hv,ring_supported (fun x hx => by rw [hx,zero_mul]),?_,?_⟩
  · intro θ r hr
    rw [ha θ r hr,norm_smul,Real.norm_of_nonneg hr.le,show ‖(θ:E)‖ = 1 by simp,mul_one]
  simp [ring_bump_zero (t:=0) (.inl (by norm_num))]

theorem annulus_cancel (p : sphere (0:E) 1) {A B U V : X}
    (h : AngularLaplacianPair A B) (k : AngularLaplacianPair U V)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : ∀ θ : sphere (0:E) 1, ∀ r : ℝ, 0 < r → f (r • (θ:E)) = ringBump r * A θ)
    (hd : ∀ θ : sphere (0:E) 1, ∀ r : ℝ, 0 < r → g (r • (θ:E)) = ringBump r * U θ)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (x : E) :
    annularLift p (A * V) x - annularLift p (B * U) x =
      f x * ambientTraceSum g x - ambientTraceSum f x * g x := by
  by_cases hx : x = 0
  · simp [hx,hf0,hg0,annularLift]
  have hr := norm_pos_iff.mpr hx
  let θ := angDir p x
  have hx' : ‖x‖ • (θ:E) = x := by unfold θ; rw [ang_dir_coe p hx,smul_inv_smul₀ hr.ne']
  have hc : ContDiff ℝ 2 (fun y : E => ringBump ‖y‖) := by
    simpa only [mul_one] using ring_cut_smooth (E:=E) (v:=fun _ => 1) contDiffOn_const
  have h1 := cutoff_trace h θ hr hf hc he
  have h2 := cutoff_trace k θ hr hg hc hd
  have e1 := he θ _ hr
  have e2 := hd θ _ hr
  dsimp only at h1 h2
  rw [hx'] at h1 h2 e1 e2
  rw [e1,e2]
  change (ringBump ‖x‖ / ‖x‖)^2 * (A θ * V θ) -
    (ringBump ‖x‖ / ‖x‖)^2 * (B θ * U θ) = _
  field_simp
  linear_combination ringBump ‖x‖ * A θ * h2 - ringBump ‖x‖ * U θ * h1
end P21481
