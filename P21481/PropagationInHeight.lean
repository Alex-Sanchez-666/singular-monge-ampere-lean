import P21481.PropagateWindow
import P21481.RadialFunctionalPos
import P21481.UniformPolarStep
import P21481.FinitePlateauTest
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem propagation_in_height (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {δ : ℝ} (hdp : 0 < δ) (hds : δ < 1/2) :
    ∃ A > (1:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, ∃ ε₀ > (0:ℝ),
      ∀ u : EntirePotential μ, ∀ ε ≤ ε₀, u.Pinched ε → ∀ t > 0,
        (u.P t ≤ (1-δ)*radialFunctional μ → u.P (A*t) ≤ (1-q)*u.P t) ∧
        ((1+δ)*radialFunctional μ ≤ u.P t → (1+q)*u.P t ≤ u.P (t/A)) := by
  have hp := radial_functional_pos μ hd
  obtain ⟨k,e,he,htest⟩ := finite_plateau_test μ alex bl bm hd
    (show 0 < δ/2 * radialFunctional μ by positivity)
  let m := k+1
  let q := min (δ/10) (e/6)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hsmall : 10*q ≤ δ := by linarith [show q ≤ δ/10 from min_le_left _ _]
  have hqe : 6*q ≤ e := by linarith [show q ≤ e/6 from min_le_right _ _]
  obtain ⟨a,ha,hb⟩ := window_step_exists (m+m) hq
  obtain ⟨r,hr,hs⟩ := uniform_polar_step μ hd ha
  refine ⟨2^(m+m),one_lt_pow₀ (by norm_num) (by unfold m; omega),q,
    ⟨hq,by linarith⟩,min e r,lt_min he hr,?_⟩
  intro u ε hε hu t ht
  refine propagate_window (by linarith : 1 ≤ 1+a)
    (hs u (hu.mono (hε.trans (min_le_right _ _)))) (fun s h => u.P_nonneg h)
    hq hds hsmall hp hb ?_ t ht
  intro s hs' hy
  apply htest u (hu.mono (hε.trans (min_le_left _ _))) s hs'
  intro n hn
  exact (hy n (hn.trans (Nat.le_succ _))).trans hqe

end P21481
