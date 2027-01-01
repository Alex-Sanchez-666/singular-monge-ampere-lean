import P21481.MedianVagueLimit
open Filter Topology
namespace P21481

theorem median_root_scale {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun i => (a i)^((d:ℝ)⁻¹)) l (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_nhds_of_tendsto_nhdsWithin ha).rpow_const
      (p:=(d:ℝ)⁻¹) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity : (d:ℝ)⁻¹ ≠ 0)] at h
  filter_upwards [ha.eventually self_mem_nhdsWithin] with i hi
  exact Real.rpow_pos_of_pos hi _

theorem median_density_coefficient {b ω : ℝ} (hb : 0 < b) (hw : 0 < ω)
    {d : ℕ} (hd : 0 < d) :
    (((1/(b*ω))^((d:ℝ)⁻¹))^d*ω)⁻¹ = b := by
  rw [Real.rpow_inv_natCast_pow (by positivity) hd.ne']
  field_simp
end P21481
