import PolydiscLean.CellCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open scoped ComplexConjugate
namespace PolydiscLean

theorem boundary_exp (x : ℝ) :
    boundaryPoint (x : Circle1) = Complex.exp (Complex.I * ((2*Real.pi*x:ℝ):ℂ)) := by
  rw [boundaryPoint,fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem arc_chord (x y : ℝ) :
    ‖boundaryPoint (x : Circle1)-boundaryPoint (y : Circle1)‖ ≤ 2*Real.pi*|x-y| := by
  have e : boundaryPoint (x : Circle1) =
      boundaryPoint (y : Circle1) * Complex.exp (Complex.I * ((2*Real.pi*(x-y):ℝ):ℂ)) := by
    rw [boundary_exp,boundary_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e,← mul_sub_one, norm_mul,show ‖boundaryPoint (y : Circle1)‖ = 1 from Circle.norm_coe _,one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))).trans_eq (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)])

theorem window_chord {x a ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 1-ρ ≤ t) (hρ1 : ρ ≤ 1)
    (hx : |x-a| ≤ t/2) :
    ‖(ρ:ℂ) * boundaryPoint (x : Circle1) - boundaryPoint (a : Circle1)‖ ≤ (1+Real.pi)*t := by
  let ξ := boundaryPoint (x : Circle1)
  let ζ := boundaryPoint (a : Circle1)
  have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
  have e : (ρ:ℂ)*ξ-ζ = ((ρ-1:ℝ):ℂ)*ξ+(ξ-ζ) := by push_cast; ring
  change ‖(ρ:ℂ)*ξ-ζ‖ ≤ _
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hρ1)]
  have h := arc_chord x a
  dsimp [ξ,ζ]
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity)]
theorem cell_cone_same_arc {x y ρ t : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hd : t/2 < 1-ρ ∧ 1-ρ ≤ t) (hxy : |x-y| ≤ t) :
    Metric.ball ((ρ:ℂ)*boundaryPoint (x : Circle1)) (t/8) ⊆ cone (8*(Real.pi+1)) (y : Circle1) := by
  let z := (ρ:ℂ)*boundaryPoint (x : Circle1)
  have nz : ‖z‖ = ρ := by
    rw [norm_mul,show ‖boundaryPoint (x : Circle1)‖ = 1 from Circle.norm_coe _,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ]
  rintro w hw
  have b := (cell_band (by rw [nz]; exact hd) hw).1
  let ξ := boundaryPoint (x : Circle1)
  let η := boundaryPoint (y : Circle1)
  have hdist : ‖z-ξ‖ = 1-ρ := by
    change ‖(ρ:ℂ)*ξ-ξ‖ = _
    rw [← sub_one_mul,norm_mul,show ‖ξ‖ = 1 from Circle.norm_coe _,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hρ1)]
    ring
  have e : ‖w-η‖ ≤ ‖w-z‖ + ‖z-ξ‖ + ‖ξ-η‖ := by
    rw [← show (w-z)+(z-ξ)+(ξ-η)=w-η by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [Metric.mem_ball,dist_eq_norm] at hw
  rw [hdist] at e
  have chord := (arc_chord x y).trans (mul_le_mul_of_nonneg_left hxy (by positivity))
  have b' := mul_lt_mul_of_pos_left b (show 0 < 8*(Real.pi+1) by positivity)
  have htπ : 0 ≤ Real.pi*t := by positivity
  exact ⟨show ‖w‖ < 1 by linarith,show ‖w-η‖ < (8*(Real.pi+1))*(1-‖w‖) by
    nlinarith [hd.2]⟩
end PolydiscLean
