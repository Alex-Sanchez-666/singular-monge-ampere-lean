import P21481.SectionVolumeDepth
import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_uniform_volume [Nontrivial E] (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (hR : 0 < R) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        let S := {y ∈ D | u y - u x - ⟪p,y-x⟫ < h}
        let d := (Module.finrank ℝ E:ℝ)
        c * h ^ (d/2) ≤ μ.real S ∧ μ.real S ≤ C * h ^ (d/2) := by
  obtain ⟨c,C,hc,hC,hvol⟩ := section_volume_depth μ ha b
  obtain ⟨δ,hδ,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  refine ⟨c,C,δ,hc,hC,hδ,?_⟩
  intro w U v g ho hi he hu hf hm y hy q hq t ht ht' S d
  let V := sectionTilt v q (v y - ⟪q,y⟫ + t)
  obtain ⟨hop,hys,_,hcl,hV,hma⟩ := hcut w U v g ho hi he hu hf hm y hy q hq t ht ht'
  have hsub : S ⊆ U := subset_closure.trans hcl
  have hmin (l : E) (hl : l ∈ S) : V y ≤ V l := by
    have h := hq l (hsub hl)
    rw [inner_sub_right] at h
    unfold V sectionTilt
    linarith
  have htV : -V y = t := by unfold V sectionTilt; ring
  have H := hvol S V g hop (isBounded_ball.subset (hsub.trans he)) hV
    (fun l hl => hf l (hsub hl)) hma y hys hmin (by rwa [htV])
  simpa only [htV] using H
end P21481
