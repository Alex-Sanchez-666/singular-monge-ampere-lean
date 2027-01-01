import P21481.NormalizedAlternatives
import P21481.SingletonPoint
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

theorem plane_fast_axis (hd : Module.finrank ℝ E = 2)
    (hf : FastAlternative f 0) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V = 1 ∧
      Tendsto (fun r => Real.log (sphereMaximum f r)/Real.log r) atTop (𝓝 2) ∧
      ∀ e : V, ‖e‖ = 1 →
        Tendsto (fun r : ℝ => f (r • (e:E))/sphereMaximum f r) atTop (𝓝 1) ∧
        Tendsto (fun r : ℝ => f ((-r) • (e:E))/sphereMaximum f r) atTop (𝓝 1) := by
  obtain ⟨k,hk,V,hv,_,hg,_,hp⟩ := hf
  have hk1 : k.val = 1 := by omega
  refine ⟨V,hv.trans hk1,?_,?_⟩
  · simpa [hk1,one_add_one_eq_two] using hg
  intro e he
  have h (v : V) (hn : ‖v‖ = 1) :
      Tendsto (fun r : ℝ => f (r • (v:E))/sphereMaximum f r) atTop (𝓝 1) := by
    have h1 := (hp rfl).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (v:E))
    rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,hn,Real.one_rpow] at h1
    exact h1
  exact ⟨h e he,by simpa only [Submodule.coe_neg,smul_neg,neg_smul] using h (-e) (by simpa using he)⟩

theorem plane_maximum_positive {M g : ℝ → ℝ} (hg : ∀ r, 0 ≤ g r)
    (h : Tendsto (fun r => g r/M r) atTop (𝓝 1)) : ∀ᶠ r in atTop, 0 < M r := by
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with r hr
  by_contra! hneg
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (hg r) hneg)) hr

end
end P21481
