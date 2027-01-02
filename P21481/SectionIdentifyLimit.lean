import P21481.SectionExpansionOfApprox
import P21481.SectionTaylorRadius
import P21481.SectionTransferError
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_identify_limit (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ r : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧ 0 < r ∧
    ∀ B C : ℝ, 0 ≤ B → 0 ≤ C → FrozenOscillation μ a b ρ B → FrozenOscillation μ a b r C →
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ e : ℕ → ℝ, Summable e ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ (w : ℕ → E → ℝ) (P : E →L[ℝ] E),
          let J := fun i => fderiv ℝ (gradient (w i)) x
          (∀ i, N ≤ i → FrozenSectionModel μ (interiorCut D u x p (h * θ^i)) (w i) (f x) ∧
            ContDiffAt ℝ 2 (w i) x ∧ ‖J i - J (i+1)‖ ≤ e i * ‖J i‖) ∧
          SecondExpansion u x p P ∧ P.det = f x ∧ P.IsSymmetric ∧
          (∀ y, f x / (‖P‖+1)^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪P y,y⟫) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ interiorCut D u x p (h * θ^i),
            |sectionTilt u p (u x - ⟪p,x⟫ + h * θ^i) y - w i y| ≤ ε*(h * θ^i)) ∧
          Tendsto J atTop (𝓝 P) ∧ ∀ n,
            dist (J (n+N)) P ≤ ∑' j, |e (n+j+N)| *
              (Real.exp (∑' i, |e (i+N)|) * ‖J N‖) := by
  obtain ⟨θ,δ,ρ,hθ,hθ',hδ,hρ,hseq⟩ := section_elliptic_limit μ ha hb hs hR
  obtain ⟨r,hr,hrad⟩ := section_taylor_radius μ ha b
  refine ⟨θ,δ,ρ,r,hθ,hθ',hδ,hρ,hr,?_⟩
  intro B C hB hC hbnd hcnd H hH
  obtain ⟨N,e,he,hN⟩ := hseq B hB hbnd H hH
  refine ⟨N,e,he,?_⟩
  intro z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh'
  obtain ⟨w,P,hw,hdet,hsym,hlow,hacc,ht,htail⟩ :=
    hN z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh'
  refine ⟨w,P,hw,?_,hdet,hsym,hlow,hacc,ht,htail⟩
  apply section_expansion_of_approx hh hθ hθ' hsym
  intro η hη
  obtain ⟨c,hc,hc'⟩ := hrad C hC hcnd (‖P‖+1) (by positivity) (η/2) (half_pos hη)
  refine ⟨c,hc,?_⟩
  intro ε hε
  obtain ⟨d,hd,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  have hhlim : Tendsto (fun i : ℕ => h * θ^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').const_mul h
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  filter_upwards [eventually_ge_atTop N,hhlim.eventually (ge_mem_nhds hd),
    ht.norm.eventually (ge_mem_nhds (by linarith : ‖P‖ < ‖P‖+1)),
    hacc (ε/2) (half_pos hε),ht.eventually (ball_mem_nhds P hη)] with i hni hle hK ha' hj
  obtain ⟨hop,hxS,hdS,_,hV,hVM⟩ :=
    hcut z D u f ho hi hout hu hf hm x hx p hp _ (by positivity) hle
  have hTaylor := hc' D u f x p _ hp (by positivity) hop
    (isBounded_ball.subset (subset_closure.trans hdS)) hxS hV
    (fun y hy => hf y hy.1) hVM (w i) (hw i hni).1 hK
  refine ⟨gradient (w i) x,?_⟩
  intro v hv
  obtain ⟨hin,herr⟩ := hTaylor v hv
  rw [dist_eq_norm] at hj
  exact section_transfer_error hp hxD (by positivity) ha' hj.le v hin herr
end P21481
