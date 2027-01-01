import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_inverse_continuous (hx : Continuous X)
    (hm : ∀ y : ℝ, StrictMono (fun x => X (x,y)))
    (hi : ∀ p y, X (T p y,y)=p) : Continuous (Function.uncurry T) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p,y⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := T p y-ε
  let v := T p y+ε
  have h1 : X (u,y) < p := (hm y (sub_lt_self _ he)).trans_eq (hi p y)
  have h2 : p < X (v,y) := (hi p y).symm.trans_lt (hm y (lt_add_of_pos_right _ he))
  have hc (x : ℝ) : Continuous (fun z : ℝ × ℝ => X (x,z.2)) :=
    hx.comp (continuous_const.prodMk continuous_snd)
  have hlo : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,y), X (u,z.2)<z.1 :=
    (isOpen_lt (hc u) continuous_fst).mem_nhds h1
  have hup : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,y), z.1<X (v,z.2) :=
    (isOpen_lt continuous_fst (hc v)).mem_nhds h2
  filter_upwards [hlo,hup] with z hzl hzu
  have a : u < T z.1 z.2 := (hm z.2).lt_iff_lt.mp (hzl.trans_eq (hi z.1 z.2).symm)
  have b : T z.1 z.2 < v := (hm z.2).lt_iff_lt.mp ((hi z.1 z.2).trans_lt hzu)
  change dist (T z.1 z.2) (T p y) < ε
  rw [Real.dist_eq,abs_lt]
  unfold u at a
  unfold v at b
  constructor <;> linarith

end
end P21481
