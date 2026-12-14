import PolydiscLean.DiscJensenTurn
open MeasureTheory Set
namespace PolydiscLean
noncomputable section

theorem discPoint_norm {x y : ℂ} {ρ : ℝ} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖(![x,y] : DiscPoint)‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr fun j => ?_
  fin_cases j
  · exact hx
  · exact hy

theorem discPoint_diff_left (y : ℂ) : Differentiable ℂ (fun x : ℂ => (![x,y] : DiscPoint)) := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const y

theorem discPoint_diff_right (x : ℂ) : Differentiable ℂ (fun y : ℂ => (![x,y] : DiscPoint)) := by
  refine differentiable_pi.mpr fun i => ?_
  fin_cases i
  · exact differentiable_const x
  · exact differentiable_id

theorem discPoint_cont {X : Type} [TopologicalSpace X] {u v : X → ℂ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun z => (![u z,v z] : DiscPoint)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hu
  · exact hv

theorem discPoint_average {X Y : Circle1 → ℂ} (hx : Continuous X) (hy : Continuous Y)
    {g : DiscPoint → ℝ} (hg : Continuous g) {b : ℂ}
    (h : ∀ x, g ![X x,b] ≤ ∫ y, g ![X x,Y y] ∂haar1) :
    (∫ x, g ![X x,b] ∂haar1) ≤ ∫ x, ∫ y, g ![X x,Y y] ∂haar1 ∂haar1 := by
  have hi : Continuous (fun x => g ![X x,b]) := hg.comp (discPoint_cont hx continuous_const)
  have hj : Continuous (fun z : Torus2 => g ![X z.1,Y z.2]) :=
    hg.comp (discPoint_cont (hx.comp continuous_fst) (hy.comp continuous_snd))
  have hk : Continuous (fun x => ∫ y, g ![X x,Y y] ∂haar1) := continuous_torus_mean (g := fun z : Torus2 => g ![X z.1,Y z.2]) hj
  exact integral_mono (compact_integrable hi) (compact_integrable hk) h

set_option maxHeartbeats 550000 in
theorem DiscJensen.start {ρ : ℝ} {g : DiscPoint → ℝ} (h : DiscJensen ρ g) (hg : Continuous g)
    {a : DiscPoint} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ ρ) (hs' : s ≤ ρ)
    (ha : ‖a 0/(r:ℂ)‖ < 1) (hb : ‖a 1/(s:ℂ)‖ < 1) (hb' : ‖a 1‖ ≤ ρ) :
    g a ≤ ∫ z : Torus2, startDensity (a 0/r) (a 1/s) z *
      g ![(r:ℂ)*boundaryPoint z.1,(s:ℂ)*boundaryPoint z.2] ∂haar2 := by
  let F := fun z : Torus2 => (![(r:ℂ)*boundaryPoint z.1,(s:ℂ)*boundaryPoint z.2] : DiscPoint)
  have hF : Continuous F := discPoint_cont (X := Torus2) (u := fun z => (r:ℂ)*boundaryPoint z.1) (v := fun z => (s:ℂ)*boundaryPoint z.2)
    ((continuous_const (y := (r:ℂ))).mul (continuous_boundaryPoint.comp continuous_fst))
    ((continuous_const (y := (s:ℂ))).mul (continuous_boundaryPoint.comp continuous_snd))
  let X := fun x => (r:ℂ)*boundaryPoint (discTurn (a 0/r) ha x)
  let Y := fun y => (s:ℂ)*boundaryPoint (discTurn (a 1/s) hb y)
  have hx : Continuous X := continuous_const.mul (continuous_boundaryPoint.comp (discTurn_continuous _ _))
  have hy : Continuous Y := continuous_const.mul (continuous_boundaryPoint.comp (discTurn_continuous _ _))
  have ht := h.turn (a := a 0) (f := fun z => ![z,a 1]) hr ha (discPoint_diff_left (a 1))
    (fun z hz => discPoint_norm (y := a 1) (hz.trans hr') hb')
  rw [show (![a 0,a 1] : DiscPoint) = a by funext i; fin_cases i <;> rfl] at ht
  have hh := startDensity_change ha hb (g := fun z => g (F z)) (hg.comp hF)
  refine le_trans (b := ∫ x, ∫ y, g ![X x,Y y] ∂haar1 ∂haar1) ?_ hh.symm.le
  refine ht.trans (discPoint_average (b := a 1) hx hy hg ?_)
  intro x
  refine h.turn (a := a 1) (f := fun z => ![X x,z]) hs hb (discPoint_diff_right (X x)) (fun z hz => discPoint_norm (x := X x) (y := z) ?_ (hz.trans hs'))
  unfold X
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_boundaryPoint,mul_one]
  exact hr'

end
end PolydiscLean
