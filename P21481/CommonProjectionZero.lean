import P21481.ShiftedVolumeSlab
import P21481.GradientTailLinear
import P21481.SmallVolumeContradiction
import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem common_projection_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (hc : ∀ v > 0, Convex ℝ (B v : Set E))
    (hz : ∀ v > 0, (0:E) ∈ (B v : Set E))
    (hf : ConvexOn ℝ (heightDomain B) (limitHeight B))
    {ρ : Measure E} (hl : (μ.restrict (heightDomain B)).map (gradient (limitHeight B)) = ρ)
    {γ l : ℝ} (hg : γ < 1) (hl' : 0 < l)
    (hv : ∀ v : ℝ, 0 < v → v ≤ 1 → l * v ^ γ ≤ μ.real (B v : Set E))
    (W : Submodule ℝ E) [Nontrivial W] (T : W ≃ₗ[ℝ] W)
    (hT : LinearMap.adjoint T.toLinearMap = T.toLinearMap)
    (ν : Measure W) [ν.IsAddHaarMeasure] {d : ℝ≥0∞} (hd : d ≠ ∞)
    (hρ : (d • singularRadialMeasure ν).map (fun p : W => (T p:E)) = ρ) :
    {z | ∀ v > 0, z ∈ (T ∘ W.orthogonalProjectionOnto) '' (B v : Set E)} = {0} := by
  ext z
  rw [mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨δ,A,hδ,hA⟩ := projected_slab_bound W T hT ν hd hρ hn
    obtain ⟨R,_,hr⟩ := (B 1).isCompact.isBounded.exists_pos_norm_le
    obtain ⟨C,hC⟩ := gradient_tail_linear μ (R := R) hδ
    let b := (1/2:ℝ) ^ Module.finrank ℝ E
    have hb : 0 < b := by unfold b; positivity
    apply small_volume_contradiction (A := A) (B := C) hg (mul_pos hb hl')
    intro v hv'
    obtain ⟨y,hy,he⟩ := h v hv'.1
    obtain ⟨hs,hs'⟩ := hA v hv' y he
    let D := interior (B v : Set E)
    have hi : D ⊆ heightDomain B := fun _ h' => ⟨v,hv'.1,h'⟩
    have hconv := hf.subset hi (hc v hv'.1).interior
    have hbound (x : E) (hx : x ∈ D) : 0 ≤ limitHeight B x ∧ limitHeight B x ≤ v :=
      ⟨height_layer_floor B hm hv'.1 (interior_subset hx) (Or.inl rfl),
        csInf_le (show BddBelow {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
          ⟨0,fun _ ht => ht.1.le⟩) (show v ∈ {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
          ⟨hv'.1,interior_subset hx⟩)⟩
    have ht := hC D _ v hv'.1 isOpen_interior hconv hbound (fun x hx =>
      mem_closedBall_zero_iff.mpr (hr x (hm hv'.1 (by simp) hv'.2 (interior_subset hx))))
    have hu := shifted_volume_slab μ (hc v hv'.1) hi (hz v hv'.1) hy hconv hbound
      (B v).isCompact.measure_lt_top.ne hl hs
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hv v hv'.1 hv'.2) hb.le).trans
      (hu.trans (add_le_add hs' ht))
  rintro rfl v hv'
  exact ⟨0,hz v hv',by simp⟩

end P21481
