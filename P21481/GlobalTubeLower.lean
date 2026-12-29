import P21481.ContactTube
import P21481.RadialDecay
import P21481.ProjectedVolume
import P21481.TubeParallelSlopes
import P21481.TubeSlopeNorm
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

variable [Nontrivial E] {u : E → ℝ} {θ : E}

theorem global_tube_lower (K : Submodule ℝ E) (θ : E) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {m : ℝ} (hm : 0 < m)
    (hl : ∀ A : Set E, IsCompact A →
      ENNReal.ofReal m * singularRadialMeasure μ A ≤ μ (slopeImage univ u A)) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      μ (slopeImage univ u (contactTube K θ b R)) ≠ ⊤ →
      c * R ^ Module.finrank ℝ K / R ^ (Module.finrank ℝ E - 1) ≤
        μ.real (slopeImage univ u (contactTube K θ b R)) := by
  obtain ⟨l,hl0,H⟩ := radial_decay_lower μ (show 0 < 2 + 2*‖θ‖ by positivity)
  have hv : 0 < μ.real (closedBall (0:E) b) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ hb).ne' measure_closedBall_lt_top.ne
  refine ⟨m*l*μ.real (closedBall (0:E) b),by positivity,?_⟩
  intro R hr hf
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hk := contactTube_compact K θ b R
  have h := H R hR _ hk.measurableSet (by
    intro x hx
    obtain ⟨z,hz,v,hv',rfl⟩ := contactTube_coordinates hx
    have hz' : ‖z‖ ≤ b := by simpa using hz
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R),
      Real.norm_of_nonneg hR.le]
    change ‖z‖ + 2*R*‖θ‖ + R*‖v‖ ≤ _
    nlinarith)
  have ht := ENNReal.toReal_mono hf
    ((mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal m from bot_le)).trans (hl _ hk))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal (show 0 ≤ l / R ^ (Module.finrank ℝ E - 1) by positivity)] at ht
  have hs := contactTube_volume μ K θ b hR
  apply le_trans _ ht
  rw [show m*l*μ.real (closedBall (0:E) b)*R^Module.finrank ℝ K/R^(Module.finrank ℝ E-1) =
    m*(l/R^(Module.finrank ℝ E-1)*(μ.real (closedBall (0:E) b)*R^Module.finrank ℝ K)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hm.le
end P21481
