import P21481.SectionFiniteDirichlet
import P21481.SectionRelativeError
import P21481.SectionErrorSeries
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_frozen_sequence (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ w : ℕ → E → ℝ, ∀ i : ℕ,
          let t := h * θ^i
          let S := interiorCut D u x p t
          let V := sectionTilt u p (u x - ⟪p,x⟫ + t)
          IsOpen S ∧ Bornology.IsBounded S ∧ ZeroBoundaryConvex S (w i) ∧
          StrictConvexOn ℝ S (w i) ∧
          (∀ A ⊆ S, MeasurableSet A →
            μ (slopeImage S (w i) A) = ENNReal.ofReal (f x) * μ A) ∧
          (N ≤ i → ∀ y ∈ S, |V y - w i y| ≤ 2 * sectionError a H s i * t) := by
  obtain ⟨θ,δ,hθ,hθ',hδ,hdec⟩ := section_geometric_decay μ ha hb hs hR
  obtain ⟨ε,hε,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  refine ⟨θ,min δ ε,hθ,hθ',lt_min hδ hε,?_⟩
  intro H hH
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((section_error_summable a H hs).tendsto_atTop_zero.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨N,?_⟩
  intro z D u f ho hi he hu hf hm hmod x hx p hp h hh hh'
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  have hcuts (i : ℕ) := hcut z D u f ho hi he hu hf hm x hx p hp (h * θ^i)
    (by positivity) ((mul_le_of_le_one_right hh.le (pow_le_one₀ hθ.le hθ'.le)).trans
      (le_min_iff.mp hh').2)
  have hd := hdec z D u f ho hi he hu hf hm x hx p hp h hh (le_min_iff.mp hh').1
  choose w hw hm' using fun i => section_constant_dirichlet μ (hcuts i).1
    (isBounded_ball.subset (hd i)) ⟨x,(hcuts i).2.1⟩ (hcuts i).2.2.2.2.1.1.1 (f x)
  refine ⟨w,?_⟩
  intro i t S V
  have hbS := isBounded_ball.subset (hd i)
  refine ⟨(hcuts i).1,hbS,hw i,?_,hm' i,?_⟩
  · apply section_strict_solution μ (hcuts i).1 hbS (hw i) ha hb
      (f:=fun _ => f x) (fun _ _ => hf x hxD)
    intro A hA hme
    rw [hm' i A hA hme,setLIntegral_const]
  intro hiN
  obtain ⟨hval,hmin,_⟩ := interiorCut_minimum hp t
  have hlo (y : E) (hy : y ∈ S) : -t ≤ V y := hval.symm.le.trans (hmin y hy.1)
  exact section_relative_error μ (hcuts i).1 (isBounded_ball.subset (hd i))
    ⟨x,(hcuts i).2.1⟩ (hcuts i).2.2.2.2.1 (hw i) (by unfold sectionError; positivity)
    (hN i hiN) (by unfold t; positivity) hlo
    (section_error_control ha hH (hf x hxD).1 (hd i) (fun y hy => hmod y hy.1 x hxD))
    (hcuts i).2.2.2.2.2 (hm' i)
end P21481
