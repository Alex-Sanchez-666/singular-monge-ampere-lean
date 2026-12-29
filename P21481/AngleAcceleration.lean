import P21481.CurveJetOps
import P21481.AngularSmooth
import P21481.AngleDerivative
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem sectionAngle_smooth (V : Submodule ℝ E) (hb : 0 < ⟪e,y⟫) :
    ContDiffAt ℝ ∞ (sectionAngle V e) y := by
  have hi : ContDiffAt ℝ ∞ (fun p => ⟪e,p⟫) y :=
    (innerSL ℝ e).contDiff.contDiffAt
  exact (hi.inv hb.ne').smul V.orthogonalProjectionOnto.contDiff.contDiffAt

theorem sectionAngle_second (V : Submodule ℝ E) (hb : 0 < ⟪e,y⟫) (v : E) :
    fderiv ℝ (fderiv ℝ (sectionAngle V e)) y v v =
      (-2*(⟪e,v⟫/⟪e,y⟫)) • angleDerivative V e y v := by
  let p := fun t : ℝ => y+t • v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have h1 : CurveJet (fun t => ⟪e,p t⟫) (fun _ => ⟪e,v⟫) 0 :=
    ⟨Eventually.of_forall fun t => (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (hp t),
      hasDerivAt_const 0 _⟩
  have h2 := curve_line_jet (sectionAngle_smooth V hb) v
  have h3 : CurveJet (fun t => V.orthogonalProjectionOnto (p t))
      (fun _ => V.orthogonalProjectionOnto v) 0 :=
    ⟨Eventually.of_forall fun t => V.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt t (hp t),
      hasDerivAt_const 0 _⟩
  have he : (fun t => ⟪e,p t⟫ • sectionAngle V e (p t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => V.orthogonalProjectionOnto (p t)) := by
    have hpos : 0 < ⟪e,p 0⟫ := by simpa [p] using hb
    filter_upwards [h1.1.self_of_nhds.continuousAt.eventually_ne hpos.ne'] with t ht
    exact smul_inv_smul₀ ht _
  have h := (curveJet_unique (curveJet_smul h1 h2) h3 he).2
  simp only [p,zero_smul,add_zero,(sectionAngle_deriv V hb).fderiv] at h
  apply (smul_right_injective V hb.ne')
  dsimp only
  rw [smul_smul,show ⟪e,y⟫ * (-2*(⟪e,v⟫/⟪e,y⟫)) = -2*⟪e,v⟫ by field_simp]
  have he' := eq_neg_of_add_eq_zero_left (show
      ⟪e,y⟫ • (fderiv ℝ (fderiv ℝ (sectionAngle V e)) y v v) +
      (⟪e,v⟫ • angleDerivative V e y v + ⟪e,v⟫ • angleDerivative V e y v) = 0 by
        rwa [← add_assoc])
  rw [he',← add_smul,← neg_smul,show -(⟪e,v⟫ + ⟪e,v⟫) = -2*⟪e,v⟫ by ring]
end P21481
