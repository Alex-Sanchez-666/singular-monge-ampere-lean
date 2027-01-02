import P21481.SectionDepthRadius
import P21481.SectionExtensionStep
import P21481.BoundedFamilyAscoli
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_extension_ascoli (hR : 0 < R) (b : ℝ)
    (Z : ℕ → E) (S : ℕ → Set E) (v f : ℕ → E → ℝ)
    (ho : ∀ i, IsOpen (S i)) (hout : ∀ i, S i ⊆ ball (Z i) R)
    (hu : ∀ i, ZeroBoundaryConvex (S i) (v i)) (hf : ∀ i y, y ∈ S i → f i y ≤ b)
    (hm : ∀ i, μ (slopeImage (S i) (v i) (S i)) =
      ∫⁻ y in S i, ENNReal.ofReal (f i y) ∂μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : E → ℝ, Continuous G ∧
      TendstoLocallyUniformly (fun i x => -(S (φ i)).indicator (v (φ i)) x) G atTop := by
  obtain ⟨M,hM,hd⟩ := section_uniform_depth μ hR b
  have hb i := hd (Z i) (S i) (v i) (f i) (ho i) (hout i) (hu i) (hf i) (hm i)
  let F := fun i x => -(S i).indicator (v i) x
  have hbound (i : ℕ) (x : E) : 0 ≤ F i x ∧ F i x ≤ M := by
    unfold F
    by_cases hx : x ∈ S i
    · rw [indicator_of_mem hx]
      constructor <;> linarith [(hb i x hx).1,(hb i x hx).2]
    rw [indicator_of_notMem hx,neg_zero]
    exact ⟨le_rfl,hM.le⟩
  have heq : Equicontinuous F := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε he
    let B := ENNReal.ofReal b * μ (ball (0:E) R)
    have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top
    obtain ⟨δ,hδ,hi⟩ := section_depth_inradius μ hR he hB
    have hmass (i : ℕ) : μ (slopeImage (S i) (v i) (S i)) ≤ B := by
      rw [hm]
      calc
        _ ≤ ∫⁻ _ in S i, ENNReal.ofReal b ∂μ :=
          setLIntegral_mono' (ho i).measurableSet (fun w hw => ENNReal.ofReal_le_ofReal (hf i w hw))
        _ ≤ B := by
          rw [setLIntegral_const]
          exact mul_le_mul_of_nonneg_left
            ((measure_mono (hout i)).trans_eq (μ.addHaar_ball_center (Z i) R)) bot_le
    filter_upwards [ball_mem_nhds x (by positivity : 0 < min (δ/2) (ε/(M/(δ/2))))] with y hy
    intro i
    have hs {w t : E} (hwt : dist w t < min (δ/2) (ε/(M/(δ/2)))) := section_extension_step hM hδ he (ho i) (hu i).1 (hb i)
      (hi _ _ _ (ho i) (hout i) (hu i) (hmass i)) hwt
    have hy' := mem_ball.mp hy
    unfold F
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hs hy',hs ((dist_comm x y).trans_lt hy')]
  obtain ⟨φ,hφ,G,hg⟩ := bounded_family_ascoli F heq (fun i x => (hbound i x).1)
    (fun x => ⟨M,by rintro _ ⟨i,rfl⟩; exact (hbound i x).2⟩)
  exact ⟨φ,hφ,G,hg.continuous (Eventually.frequently (Eventually.of_forall fun i => heq.continuous (φ i))),hg⟩
end P21481
