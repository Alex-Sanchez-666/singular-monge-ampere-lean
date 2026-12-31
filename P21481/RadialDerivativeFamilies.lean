import P21481.RadialLinearSolution
import P21481.C2HessianForm
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem radial_continuous_family {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (f : ℝ → S → ℝ) (hc : Continuous (fun q : Ioi (0:ℝ) × S => f q.1.val q.2)) :
    ∃ F : ℝ → C(S,ℝ), ContinuousOn F (Ioi (0:ℝ)) ∧ ∀ r > 0, ∀ θ, F r θ = f r θ := by
  let G : C(Ioi (0:ℝ) × S,ℝ) := ⟨_,hc⟩
  let F := fun r : ℝ => if h : 0 < r then G.curry ⟨r,h⟩ else 0
  refine ⟨F,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (Ioi (0:ℝ)).domRestrict F = ⇑G.curry := by
      funext r
      exact dite_eq_left r.property
    rw [he]
    exact G.curry.continuous
  intro r hr θ
  unfold F
  rw [dite_eq_left hr]
  rfl

theorem radial_derivative_families {Z : E → ℝ} (hz : ∀ x ≠ 0, ContDiffAt ℝ 2 Z x) :
    ∃ F G H : ℝ → C(sphere (0:E) 1,ℝ),
      ContinuousOn G (Ioi 0) ∧ ContinuousOn H (Ioi 0) ∧
      (∀ r > 0, ∀ θ : sphere (0:E) 1, F r θ = Z (r • (θ:E))) ∧
      (∀ r > 0, ∀ θ : sphere (0:E) 1, G r θ = lineFirst Z (r • (θ:E)) θ) ∧
      (∀ r > 0, ∀ θ : sphere (0:E) 1, H r θ = lineSecond Z (r • (θ:E)) θ) := by
  let S := sphere (0:E) 1
  let X := fun q : Ioi (0:ℝ) × S => q.1.val • (q.2:E)
  have hc : Continuous X := by unfold X; fun_prop
  have hm (q : Ioi (0:ℝ) × S) : ContDiffAt ℝ 2 Z (X q) :=
    hz _ (smul_ne_zero (show 0 < q.1.val from q.1.property).ne'
      (norm_pos_iff.mp (by simp [S])))
  have ht : Continuous (fun q : Ioi (0:ℝ) × S => (q.2:E)) := by fun_prop
  obtain ⟨F,_,hf⟩ := radial_continuous_family (fun r (θ : S) => Z (r • (θ:E)))
    (continuous_iff_continuousAt.mpr fun q => (hm q).continuousAt.comp hc.continuousAt)
  obtain ⟨G,cg,hg⟩ := radial_continuous_family (fun r (θ : S) => lineFirst Z (r • (θ:E)) θ)
    (continuous_iff_continuousAt.mpr fun q =>
      (((hm q).fderiv_right (m:=1) (by norm_num)).continuousAt.comp hc.continuousAt).clm_apply
        ht.continuousAt)
  obtain ⟨H,ch,hh⟩ := radial_continuous_family (fun r (θ : S) => lineSecond Z (r • (θ:E)) θ)
    (continuous_iff_continuousAt.mpr fun q =>
      (((((hm q).fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0)
        (by norm_num)).continuousAt.comp hc.continuousAt).clm_apply ht.continuousAt).clm_apply
          ht.continuousAt)
  exact ⟨F,G,H,cg,ch,hf,hg,hh⟩

end P21481
