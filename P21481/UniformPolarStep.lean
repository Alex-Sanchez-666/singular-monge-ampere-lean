import P21481.EntirePotential
import P21481.PolarStepObstruction
open MeasureTheory Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem uniform_polar_step (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched ε →
      ∀ t > 0, u.P (t*2) ≤ (1+δ) * u.P t := by
  by_contra! bad
  let e := fun i : ℕ => (1 / ((i:ℝ)+1)) / 2
  have hp (i) : 0 < e i := by unfold e; positivity
  have hb (i) : e i ≤ 1/2 := by
    unfold e
    gcongr
    exact div_le_self zero_le_one (by simp)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ))
  choose u hu t ht hbad using fun i => bad (e i) (hp i)
  exact polar_step_obstruction μ hd (fun i => (u i).f) t ht
    (fun i => (u i).convex) (fun i => (u i).nonneg) (fun i => (u i).zero)
    (fun i => (u i).ν) (fun i => (u i).mass) hb he hu hδ (fun i => (hbad i).le)

end P21481
