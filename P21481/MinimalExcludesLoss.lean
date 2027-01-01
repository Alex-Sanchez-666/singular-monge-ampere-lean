import P21481.EmbeddedChartRebase
import P21481.EmbeddedLimitRank
import P21481.LateFamilyOfLoss
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem minimal_excludes_loss (W : Submodule ℝ E) [Nontrivial W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    {U : ℕ → Set (E → ℝ)} {s : ℕ → ℝ} {X : C(Ioi (0:ℝ), NonemptyCompacts E)}
    (hx : X ∈ lateFamily U s) (hmin : ∀ Y ∈ lateFamily U s, Module.finrank ℝ W ≤ longDimension Y)
    {b : ℝ} (hb : 0 < b) (u : EntirePotential μ) (hp : u.Pinched 0)
    (he : ∀ v, (X v : Set E) = W.subtype '' sectionAt univ (b • u.f) v.val)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ u.f t) ≤
        B*t^(1 - ((Module.finrank ℝ W:ℝ)+1)⁻¹ - ξ) := by
  intro hl
  obtain ⟨r,_,⟨C,hc⟩,hd,_⟩ := late_family_of_loss (fun _ => u)
    (fun _ => hp.mono (by norm_num)) hξ (fun _ => hl) (fun _ => {u.f})
    (fun _ => rfl) (by
      intro i f hf
      have hh : f = u.f := hf
      subst f
      exact ⟨u,rfl,hp.mono (by norm_num),fun _ _ => rfl⟩)
  obtain ⟨i,f,t,A,_,_,hf,ha,ht⟩ := lateFamily_sequence hc
  have hre (n : ℕ) := embedded_chart_rebase W hx hb he
    (show PhysicalChart u.f (t n) (A n) by rw [← (show f n = u.f from hf n)]; exact ha n)
  obtain ⟨Y,hy,hr⟩ := embedded_limit_rank W ht hre
  exact (hd C hc).not_ge ((hmin Y hy).trans hr)

end P21481
