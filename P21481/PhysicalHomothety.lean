import P21481.ScaledProjectionChart
import P21481.ImageDiameter
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem physical_homothety (Q : E →L[ℝ] E)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) {a : ℝ} (ha : 0 < a)
    (B K : NonemptyCompacts E) (r : ℝ)
    (he : let W := LinearMap.range Q.toLinearMap
          W.orthogonalProjectionOnto '' (B:Set E) =
            r • (W.orthogonalProjectionOnto '' (K:Set E))) :
    (bodyImage (a • Q) B : Set E) = r • (bodyImage (a • Q) K : Set E) := by
  let W := LinearMap.range Q.toLinearMap
  obtain ⟨T,_,ht⟩ := scaled_projection_chart Q hs ha
  have h (x y : E) (hxy : W.orthogonalProjectionOnto x = r • W.orthogonalProjectionOnto y) :
      a • Q x = r • a • Q y := by
    rw [← ht, ← ht, hxy, map_smul]
    rfl
  change (fun x => a • Q x) '' (B:Set E) =
    (fun x : E => r • x) '' ((fun x => a • Q x) '' (K:Set E))
  rw [image_image]
  change W.orthogonalProjectionOnto '' (B:Set E) =
    (fun z : W => r • z) '' (W.orthogonalProjectionOnto '' (K:Set E)) at he
  rw [image_image] at he
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,heq⟩ := he.subset ⟨x,hx,rfl⟩
    exact ⟨y,hy,(h x y heq.symm).symm⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,heq⟩ := he.symm.subset ⟨y,hy,rfl⟩
    exact ⟨x,hx,h x y heq⟩

end P21481
