import P21481.SectionGeometricDecay
import P21481.SectionBlowupLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_constant_blowup (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ : ℝ, 0 < ρ ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ H : ℝ, 0 ≤ H → (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        SectionConstantBlowup μ (fun i => interiorCut D u x p (h * θ^i))
          (fun i => sectionTilt u p (u x - ⟪p,x⟫ + h * θ^i)) x (f x) ρ := by
  obtain ⟨θ,δ,hθ,hθ',hδ,hdec⟩ := section_geometric_decay μ ha hb hs hR
  obtain ⟨ε,hε,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  obtain ⟨ρ,hρ,hlimit⟩ := section_blowup_limit μ ha hb
  refine ⟨θ,min δ ε,ρ,hρ,hθ,hθ',lt_min hδ hε,?_⟩
  intro z D u f ho hi he hu hf hm H hH hmod x hx p hp h hh hh'
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  have hcuts (i : ℕ) := hcut z D u f ho hi he hu hf hm x hx p hp (h * θ^i)
    (by positivity) ((mul_le_of_le_one_right hh.le (pow_le_one₀ hθ.le hθ'.le)).trans
      (le_min_iff.mp hh').2)
  refine hlimit _ _ x f (fun i => s/4 * (1/2:ℝ)^i) H hH ?_ (fun i => (hcuts i).1)
    (hdec z D u f ho hi he hu hf hm x hx p hp h hh (le_min_iff.mp hh').1)
    (fun i => (hcuts i).2.2.2.2.1) (fun _ y hy => hf y hy.1)
    (fun i => (hcuts i).2.2.2.2.2) (fun i => (hcuts i).2.1)
    (fun i y hy => (interiorCut_minimum hp (h * θ^i)).2.1 y hy.1)
    (fun _ y hy => hmod y hy.1 x hxD)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (s/4)
end P21481
