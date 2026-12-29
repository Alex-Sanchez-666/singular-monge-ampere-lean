import P21481.ConeModelDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

theorem coneModel_scale {l n a : ℕ} (hd : Module.finrank ℝ E = l+n+1)
    (hn : Module.finrank ℝ V = n) (hl : l = a+n+2)
    (he : ‖e‖ = 1) (ho : e ∈ Vᗮ) (hw : IsOpen W) (hk : IsCompact (closure W))
    (hc : Convex ℝ W) (h0 : 0 ∈ W)
    (hgeom : Module.finrank ℝ V = 1 ∨ PositiveBoundaryCurvature W) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ y ∈ sectionCone e W,
      let M := coneModel (V:=V) ⟨e,ho⟩ l a W y
      let S := coneScale e l a W y
      b*S^(l+n) ≤ |M.det| ∧ |M.det| ≤ B*S^(l+n) := by
  obtain ⟨hs,_,_,_,_,_⟩ := gaugeSq_bounds hc (hw.mem_nhds h0)
    (hk.isBounded.subset subset_closure) (curved_of_geometry hw hc h0 hgeom)
  have hq (z : V) (h : z ∈ W) : 0 ≤ gaugeSq W z ∧ gaugeSq W z < 1 :=
    ⟨sq_nonneg _,(gaugeSq_sublevel hw hc h0 z).mp h⟩
  obtain ⟨b,B,hb,hB,H⟩ := normal_coefficient_bounds hs (gaugeSq_scale W) hq hk
  refine ⟨b,B*2,hb,by positivity,?_⟩
  intro y hy M S
  have hi := real_inner_le_norm e y
  rw [he,one_mul] at hi
  have hu := div_le_one_of_le₀ (pow_le_pow_left₀ hy.1.le hi 2) (sq_nonneg _)
  have hs' : 0 < S := div_pos (angularWeight_pos l a hy.1)
    (Real.rpow_pos_of_pos (sub_pos.mpr (hq _ hy.2).2) _)
  obtain ⟨h1,h2⟩ := H _ hy.2
  have h3 := hb.trans_le h1
  have hlo := h1.trans (le_mul_of_one_le_right h3.le
    (le_add_of_nonneg_right (by positivity : 0 ≤ ⟪e,y⟫^2/‖y‖^2)))
  have hhi := mul_le_mul h2 (show 1+⟪e,y⟫^2/‖y‖^2 ≤ 2 by linarith) (by positivity) hB.le
  have hpow := pow_nonneg hs'.le (l+n)
  unfold M
  rw [coneModel_det hd hn hl he ho hw hc h0 hy,abs_of_nonneg
    (mul_nonneg (hb.le.trans hlo) hpow)]
  exact ⟨mul_le_mul_of_nonneg_right hlo hpow,mul_le_mul_of_nonneg_right hhi hpow⟩
end P21481
