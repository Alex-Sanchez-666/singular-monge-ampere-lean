import P21481.HomogeneousHessian
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
open Metric
variable [FiniteDimensional ℝ E]

theorem uniform_hessian_bounds {f : E → ℝ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hh : ∀ z, ∀ r : ℝ, 0 < r → f (r • z) = r^2*f z)
    (hp : ∀ z, z ≠ 0 → ∀ v, v ≠ 0 → 0 < lineSecond f z v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z, z ≠ 0 → ∀ v,
      c*‖v‖^2 ≤ lineSecond f z v ∧ lineSecond f z v ≤ C*‖v‖^2 := by
  let S := sphere (0:E) 1
  let H := fun p : E × E => lineSecond f p.1 p.2
  have hne (z : E) (hz : z ∈ S) : z ≠ 0 := by
    intro h
    simp [h,S] at hz
  have hH : ContinuousOn H (S ×ˢ S) := by
    intro z hz
    have hd := (((hs _ (hne _ hz.1)).fderiv_right (m:=∞) (by simp)).fderiv_right
      (m:=∞) (by simp)).continuousAt
    have hf : ContinuousAt (fun p : E × E => fderiv ℝ (fderiv ℝ f) p.1) z :=
      hd.comp continuousAt_fst
    exact ((hf.clm_apply continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt
  have hpos : ∀ z ∈ S ×ˢ S, 0 < H z := fun z hz => hp _ (hne _ hz.1) _ (hne _ hz.2)
  have hK : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have he : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ S ×ˢ S, c ≤ H z ∧ H z ≤ C := by
    rcases (S ×ˢ S).eq_empty_or_nonempty with h|h
    · exact ⟨1,1,one_pos,one_pos,by simp [h]⟩
    obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn h hH
    obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn h hH
    exact ⟨H u,H v,hpos u hu,hpos v hv,fun _ hz => ⟨hmin hz,hmax hz⟩⟩
  obtain ⟨c,C,hc,hC,h⟩ := he
  refine ⟨c,C,hc,hC,?_⟩
  intro z hz v
  by_cases hv : v = 0
  · simp [hv,lineSecond]
  have hn (y : E) (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ S := by
    rw [show S = sphere (0:E) 1 from rfl,mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  obtain ⟨h1,h2⟩ := h (‖z‖⁻¹ • z,‖v‖⁻¹ • v) ⟨hn z hz,hn v hv⟩
  rw [hessian_normalized hs hh hz hv]
  exact ⟨mul_le_mul_of_nonneg_right h1 (sq_nonneg _),mul_le_mul_of_nonneg_right h2 (sq_nonneg _)⟩
end P21481
