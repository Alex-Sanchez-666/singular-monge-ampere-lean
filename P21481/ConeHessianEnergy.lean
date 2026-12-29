import P21481.ConePotentialSecond
import P21481.RadialEstimates
import P21481.MixedEnergyBounds
import P21481.AngularGradientValue
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem cone_hessian_energy {l a : ℕ} (ha : 0 < a) (hl : a+1 < l) (e : E)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    let k := coneKernel (l:ℝ)⁻¹ (gaugeSq W)
    let g := angularIntegral a k
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ sectionCone e W, ∀ v,
      let Z := lineSecond (angularPotential e l a (coneFactor a τ k)) y v
      let J := radialEnergy e y v
      let A := lineSecond g (sectionAngle V e y) (angleDerivative V e y v)
      let H := rayMono e l a y
      c*(H*(J+A)) ≤ Z ∧ Z ≤ C*(H*(J+A)) := by
  intro k g
  let β := (l:ℝ)⁻¹
  have hl' : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  have hb : 0 < β := by unfold β; positivity
  have hb' : β < 1 := inv_lt_one_of_one_lt₀ hl'
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (ho.mem_nhds h0)
    (hw.isBounded.subset subset_closure) (curved_of_geometry ho hc h0 hgeom)
  have hq (z : V) (h : z ∈ W) := (gaugeSq_sublevel ho hc h0 z).mp h
  have ht : Continuous (gaugeSq W) := (continuous_gauge hc (ho.mem_nhds h0)).pow 2
  have hne (z : V) (h : 0 < gaugeSq W z) : z ≠ 0 := by intro he; simp [he,gaugeSq] at h
  have hk : ContDiffOn ℝ ∞ k W :=
    fun z h => (coneKernel_smooth ht hb (fun y hy => hs y (hne y hy)) (hq z h)).contDiffWithinAt
  obtain ⟨M,N,hM,hN,hval⟩ := angular_gradient_and_value a hb hb' ho hw hc h0 hgeom
  let r := 1/(l:ℝ)
  let R := radialUpper l a
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < R := by unfold R radialUpper; positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < r/(4*N*R) by positivity))]
    with τ htau hsmall
  have hτ : 0 < τ := htau
  have hsm : 4*τ*N*R ≤ r := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*N*R)).mp (show τ < _ from hsmall)
    linarith
  refine ⟨min (r/2) (τ/2),max ((1+τ*M)*R+r/2) (2*τ),by positivity,by positivity,?_⟩
  intro y hy v Z J A H
  obtain ⟨h1,h2,h3⟩ := hval _ hy.2
  have hu := h3 (angleDerivative V e y v)
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hu) hN
  obtain ⟨h4,h5,h6⟩ := radial_estimates ha hl hy.1 v
  have hf : 1 ≤ coneFactor a τ k (sectionAngle V e y) :=
    le_add_of_nonneg_right (mul_nonneg hτ.le h1)
  have hf' : coneFactor a τ k (sectionAngle V e y) ≤ 1+τ*M :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hτ.le)
  have hJ : 0 ≤ J := by unfold J radialEnergy; positivity
  have hh := mixed_energy_bounds hJ hA hr hN hf hf' h4 h5 h6 hu hτ hsm
  have hp : 0 < H := rayMono_pos hy.1 _ _
  unfold Z
  rw [conePotential_second l a τ ho hc h0 hk hy v,mul_left_comm (min _ _) H,mul_left_comm (max _ _) H]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hp.le,mul_le_mul_of_nonneg_left hh.2 hp.le⟩
end P21481
