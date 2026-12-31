import P21481.HomogeneousBallOfPosition
import P21481.SoftPositionLimit
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]


/-- A reduction to estimates for regularized position tests.
The centers may depend on the regularization but must converge to the
same center for every exponent. -/
theorem homogeneous_ball_of_soft_position (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hfin : c ≠ ∞) (hf : μ.withDensity w (D ∩ (K:Set E)) ≠ ∞)
    (hK : Convex ℝ (K:Set E)) (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d) :
    let h := fun x => bodyGain K x 0
    let g := gauge (K:Set E)
    let u := fun y => polarUnit (gradient G y)
    ∀ m : E,
      (∀ T : E → ℝ, Measurable T → (∀ x, 0 ≤ T x) →
        Integrable (fun θ : sphere (0:E) 1 => T θ) μ.toSphere →
        (∀ᵐ θ : sphere (0:E) 1 ∂μ.toSphere,
          ∃ H : E →L[ℝ] E, SecondExpansion h (θ:E) (gradient h θ) H ∧
            T θ = LinearMap.trace ℝ E H.toLinearMap) →
        ∀ b : ℝ, 1 < b → b < d →
        ∃ (η : ℕ → ℝ) (a : ℕ → E) (C : ℝ≥0∞),
          (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝[>] 0) ∧ Tendsto a atTop (𝓝 m) ∧ C ≠ ∞ ∧
          ∀ n, (∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
            ENNReal.ofReal (‖(g y + η n)⁻¹ • y - a n‖^2) ∂μ.withDensity w) ≤
          (∫⁻ y, ENNReal.ofReal (Real.exp (-(g y ^ b))) *
            ENNReal.ofReal (h (u y) / (b * g y ^ b) * T (u y)) ∂μ.withDensity w) +
          C * ∫⁻ y, ENNReal.ofReal (Real.exp (-(g y^b)) * softRadialError b (η n) (g y))
            ∂μ.withDensity w) →
      Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  intro h g u m hl
  apply homogeneous_ball_of_position μ alex K ho hc hw hm hd hg he hp hfin hf hK hn hk m
  intro T ht htp hti ha b hb hbd
  obtain ⟨η,a,C,hη,htη,hta,hC,hineq⟩ := hl T ht htp hti ha b hb hbd
  exact soft_position_limit μ K ho hc hw hm hd hg he (by omega) hp hfin hf hb hbd
    hη htη hta hC hineq

end P21481
