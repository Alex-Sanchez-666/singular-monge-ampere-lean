import P21481.LocalScaledJet
import P21481.AngularLaplacianPair
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

noncomputable def ambientTraceSum (f : E → ℝ) (x : E) :=
  ∑ i, lineSecond f x (stdOrthonormalBasis ℝ E i)

theorem cutoff_trace {A B : C(sphere (0:E) 1,ℝ)} (h : AngularLaplacianPair A B)
    (θ : sphere (0:E) 1) {r : ℝ} (hr : 0 < r) {ρ : ℝ → ℝ} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 (fun x : E => ρ ‖x‖))
    (he : ∀ z : sphere (0:E) 1, ∀ s : ℝ, 0 < s → f (s • (z:E)) = ρ s * A z) :
    let g := fun x : E => ρ ‖x‖
    ρ r * B θ = r^2 * (ambientTraceSum f (r • (θ:E)) -
      A θ * lineSecond g (r • (θ:E)) (θ:E)) -
      ((Module.finrank ℝ E:ℝ)-1)*r*(A θ * lineFirst g (r • (θ:E)) (θ:E)) := by
  intro g
  obtain ⟨v,hv,ha,hb⟩ := h
  have hθ : ‖(θ:E)‖ = 1 := by simp
  have ht : (θ:E) ≠ 0 := norm_pos_iff.mp (by rw [hθ];norm_num)
  have hv' := hv.contDiffAt (isOpen_compl_singleton.mem_nhds (show (θ:E) ∈ ({0}ᶜ : Set E) from ht))
  let U := fun y : E => f (r • (‖y‖⁻¹ • y))
  have hu : ContDiffAt ℝ 2 U (θ:E) := hf.contDiffAt.comp _ (contDiffAt_const.smul
    (((contDiffAt_norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul contDiffAt_id))
  have heq : ∀ᶠ y in 𝓝 (θ:E), U y = ρ r * v y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show (θ:E) ∈ ({0}ᶜ : Set E) from ht)] with y hy
    have hn := norm_pos_iff.mpr (show y ≠ 0 from hy)
    let z : sphere (0:E) 1 := ⟨‖y‖⁻¹ • y,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']⟩
    have hy' := ha z ‖y‖ hn
    change v (‖y‖ • ‖y‖⁻¹ • y) = _ at hy'
    rw [smul_inv_smul₀ hn.ne'] at hy'
    exact (he z r hr).trans (by rw [hy'])
  have hsum : ambientTraceSum U (θ:E) = ρ r * B θ := by
    rw [hb,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let w := stdOrthonormalBasis ℝ E i
    have hlim : Tendsto (fun t : ℝ => (θ:E) + t • w) (𝓝 0) (𝓝 (θ:E)) := by
      simpa using (show Continuous (fun t : ℝ => (θ:E) + t • w) by fun_prop).tendsto 0
    exact (local_scaled_jet (v:=w) (w:=w) hu hv' (hlim.eventually heq)).2
  have hj := radial_jet_cancel (θ:=(θ:E)) (a:=A θ) hr hf.contDiffAt hg.contDiffAt
    (fun s hs => by rw [he θ s hs,norm_smul,hθ,Real.norm_of_nonneg hs.le,mul_one,mul_comm])
  rw [← hsum]
  unfold ambientTraceSum U
  rw [polar_laplacian hθ r (Z:=f) hf.contDiffAt,hj.1,hj.2]
end P21481
