import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

theorem section_recenter_zero (hu : ZeroBoundaryConvex D u) (x : E) :
    ZeroBoundaryConvex ((fun w => w+x) ⁻¹' D) (fun w => u (w+x)) := by
  have he (w y : E) {t l : ℝ} (ht : t+l = 1) :
      t • w + l • y + x = t • (w+x) + l • (y+x) := by
    have h : t • x + l • x = x := by rw [← add_smul,ht,one_smul]
    rw [smul_add,smul_add,add_add_add_comm (t • w) (t • x),h]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro w hw y hy t l ht hl h
    change t • w + l • y + x ∈ D
    rw [he w y h]
    exact hu.1.1 hw hy ht hl h
  · intro w hw y hy t l ht hl h
    change u (t • w + l • y + x) ≤ t • u (w+x) + l • u (y+x)
    rw [he w y h]
    exact hu.1.2 hw hy ht hl h
  · let T := Homeomorph.addRight x
    apply hu.2.1.comp T.continuous.continuousOn
    change closure (T ⁻¹' D) ⊆ T ⁻¹' closure D
    rw [T.preimage_closure]
  intro w hw
  apply hu.2.2
  change w ∈ (Homeomorph.addRight x) ⁻¹' frontier D
  rwa [Homeomorph.preimage_frontier]

theorem section_recenter_slope (x : E) {y : E} :
    p ∈ slopes ((fun w => w+x) ⁻¹' D) (fun w => u (w+x)) y ↔ p ∈ slopes D u (y+x) := by
  constructor
  · intro h w hw
    have ht := h (w-x) (show w-x+x ∈ D by rwa [sub_add_cancel])
    change u (y+x) + ⟪p,w-x-y⟫ ≤ u (w-x+x) at ht
    rw [sub_add_cancel,show w-x-y = w-(y+x) by abel] at ht
    exact ht
  intro h w hw
  simpa only [add_sub_add_right_eq_sub] using h (w+x) hw

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_recenter_mass (x : E)
    (hm : ∀ B ⊆ D, MeasurableSet B →
      μ (slopeImage D u B) = ∫⁻ w in B, ENNReal.ofReal (f w) ∂μ)
    (hs : A ⊆ (fun w => w+x) ⁻¹' D) (ha : MeasurableSet A) :
    μ (slopeImage ((fun w => w+x) ⁻¹' D) (fun w => u (w+x)) A) =
      ∫⁻ w in A, ENNReal.ofReal (f (w+x)) ∂μ := by
  let B := (fun w => w-x) ⁻¹' A
  have hb : MeasurableSet B := ha.preimage (by fun_prop)
  have hd : B ⊆ D := by
    intro w hw
    have h : w-x+x ∈ D := hs hw
    rwa [sub_add_cancel] at h
  have he : slopeImage ((fun w => w+x) ⁻¹' D) (fun w => u (w+x)) A = slopeImage D u B := by
    ext q
    constructor
    · rintro ⟨w,hw,hq⟩
      exact ⟨w+x,show w+x-x ∈ A by simpa using hw,(section_recenter_slope x).mp hq⟩
    rintro ⟨w,hw,hq⟩
    refine ⟨w-x,hw,(section_recenter_slope x).mpr ?_⟩
    rwa [sub_add_cancel]
  rw [he,hm B hd hb,← lintegral_indicator hb,← lintegral_indicator ha,
    ← lintegral_add_right_eq_self (B.indicator (fun w => ENNReal.ofReal (f w))) x]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A <;> simp [indicator,B,hw]
end P21481
