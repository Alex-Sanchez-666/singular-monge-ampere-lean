import P21481.SectionConvex
import P21481.SectionNormals
import P21481.HomogeneousRankImage
import P21481.InverseConstruction
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {F : E → E} {H : E → ℝ} {J : E → E →L[ℝ] E} {d : ℕ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Reduction of the section construction to analytic estimates on the potential. -/
theorem section_transport (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (h0 : 0 ∈ W)
    (hw : IsOpen W) (hW : Bornology.IsBounded W)
    (hj : Module.finrank ℝ V + 1 < Module.finrank ℝ E) (hd : 0 < d)
    (hF : ∀ z ∈ sectionCone e W, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hz : H 0 = 0) (hn : ∀ z ∈ sectionCone e W, 0 ≤ H z)
    (hdiff : ∀ z ∈ sectionCone e W, DifferentiableAt ℝ H z)
    (hs : ∀ z ∈ sectionCone e W, ∀ y ∈ insert 0 (sectionCone e W), y ≠ z →
      H z + ⟪F z,y-z⟫ < H y)
    (hJ : ∀ z ∈ sectionCone e W, HasStrictFDerivAt F (J z) z)
    (hb : Bornology.IsBounded (rankSublevel (sectionCone e W) F))
    (hc : Convex ℝ (rankSublevel (sectionCone e W) F))
    (hl : closure (rankSublevel (sectionCone e W) F) ⊆ insert 0 (sectionCone e W))
    {c C : ℝ} (hp : 0 < c) (hpC : c ≤ C)
    (hp' : ∀ z ∈ sectionCone e W, c ≤ inverseDensity μ F J z ∧ inverseDensity μ F J z ≤ C) :
    let X := rankSublevel (sectionCone e W) F
    let u := supportConjugate X H
    RealizedTransport μ X H F (inverseDensity μ F J) ∧ IsOpen X ∧
      (0:E) ∈ frontier X ∧ outerNormals X (gradient u 0) = sectionPolar e W ∧
      Module.finrank ℝ (Submodule.span ℝ (outerNormals X (gradient u 0))) =
        Module.finrank ℝ V + 1 ∧
      gradient (dualBall u) '' X = ball (0:E) 1 \ sectionPolar e W := by
  intro X u
  have hcone := sectionCone_open e hw
  have hsub : X ⊆ sectionCone e W := fun _ h => h.1
  have hopen : IsOpen X := by
    apply isOpen_iff_mem_nhds.mpr
    intro z h
    exact inter_mem (hcone.mem_nhds h.1)
      ((hJ z h.1).hasFDerivAt.continuousAt.norm.eventually (gt_mem_nhds h.2))
  have hpos : ∀ z ∈ sectionCone e W, 0 < ⟪F z,z⟫ := by
    intro z h
    have hnz : (0:E) ≠ z := by
      rintro rfl
      have := h.1
      simp at this
    have hi := hs z h 0 (mem_insert _ _) hnz
    rw [hz,zero_sub,inner_neg_right] at hi
    linarith [hn z h]
  have hm : ∀ y ∈ sectionCone e W, ∀ z ∈ sectionCone e W, ⟪F y - F z,y-z⟫ ≥ 0 := by
    intro y hy z hz'
    by_cases h : y = z
    · simp [h]
    have h1 := hs y hy z (mem_insert_of_mem _ hz') (Ne.symm h)
    have h2 := hs z hz' y (mem_insert_of_mem _ hy) h
    rw [inner_sub_right] at h1 h2
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    linarith
  have hnz : ∀ z ∈ sectionCone e W, (J z).det ≠ 0 := by
    intro z h heq
    have hh := hp.trans_le (hp' z h).1
    simp [inverseDensity,heq] at hh
  have hi := homogeneous_rank_image hd he hcone ⟨_,sectionCone_vector he ho h0⟩
    (fun _ h => h.1) (fun _ h _ hr => sectionCone_smul h hr) hF hm hpos hb hl hJ hnz
  rw [sectionCone_normals he ho h0] at hi
  have hk : Submodule.span ℝ (sectionPolar e W) ≠ ⊤ := by
    intro ht
    have hh := sectionPolar_dimension he ho hW
    rw [ht,finrank_top] at hh
    omega
  have hcov : ∀ᵐ x ∂rankLaw μ, x ∈ F '' X := by
    apply rank_coverage_off_subspace μ _ hk
    intro x hx h
    rw [hi]
    exact ⟨hx,fun h' => h (Submodule.subset_span h')⟩
  have hreal := realize_inverse_potential μ hopen hc hb hz (fun z h => hn z h.1)
    (fun z h => hdiff z h.1) (F:=F) (fun z h y hy => by
      by_cases h' : y = z
      · simp [h']
      exact (hs z h.1 y (insert_subset_insert hsub hy) h').le)
    (fun z h => (hJ z h.1).hasFDerivAt)
    (strict_support_injective (H:=H) (fun z h y hy => hs z h.1 y (mem_insert_of_mem _ hy.1)))
    (fun _ h => mem_ball_zero_iff.mpr h.2) hcov hp hpC (fun z h => hp' z h.1)
  obtain ⟨hno,hdim,hfr⟩ := sectionSublevel_normals he ho h0 hW hd hF
  refine ⟨hreal,hopen,hfr,?_⟩
  obtain ⟨_,_,_,_,_,_,hg,_,_,himg⟩ := hreal
  change gradient u 0 = 0 at hg
  rw [hg]
  exact ⟨hno,hdim,himg.trans hi⟩
end P21481
