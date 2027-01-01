import P21481.PlaneGreenNormalized
import P21481.PlaneKernelUniform
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section


variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_potential_continuous (h : PlaneCoordinates U X Y T) (hx : Continuous X) :
    Continuous U := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  let f := fun z : ℝ × ℝ => U (x,y)+X (x,y)*(z.1-x)+Y (x,y)*(z.2-y)
  let g := fun z : ℝ × ℝ => U (x,y)-X z*(x-z.1)-Y z*(y-z.2)
  have hf : Continuous f := by unfold f; fun_prop
  have hy := h.vertical
  have hg : Continuous g := by unfold g; fun_prop
  have hf' : f (x,y) = U (x,y) := by simp [f]
  have hg' : g (x,y) = U (x,y) := by simp [g]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hf' ▸ hf.tendsto (x,y) : Tendsto f (𝓝 (x,y)) (𝓝 (U (x,y))))
    (hg' ▸ hg.tendsto (x,y) : Tendsto g (𝓝 (x,y)) (𝓝 (U (x,y))))
  · exact fun z => h.support x y z.1 z.2
  rintro ⟨u,v⟩
  change U (u,v) ≤ U (x,y)-X (u,v)*(x-u)-Y (u,v)*(y-v)
  linarith only [h.support u v x y]

end
end P21481
