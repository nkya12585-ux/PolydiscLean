import PolydiscLean.PropDisc
import Mathlib.Analysis.Fourier.AddCircleMulti
open Filter Set AddCircle UnitAddTorus
open scoped Topology
namespace PolydiscLean
noncomputable section

def pairPoint (x : Torus2) : DiscPoint := ![boundaryPoint x.1,boundaryPoint x.2]

theorem pairPoint_cont : Continuous pairPoint := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_boundaryPoint.comp continuous_fst
  · exact continuous_boundaryPoint.comp continuous_snd

def pairFixed (w : DiscPoint) := w 0 = 0 ∨ w 1 = 0 ∨ w 0 = 1

def PairLift (g : Torus2 → ℂ) :=
  ∀ᶠ n : ℕ in atTop, ∃ P : DiscTest, (∀ w, pairFixed w → MvPolynomial.eval w P = 0) ∧
    ∀ x, MvPolynomial.eval (pairPoint x) P = (g x - g (0,x.2)) *
      boundaryPoint (fastPair.wave n x)

theorem fastPair_wave (n : ℕ) (x : Torus2) :
    boundaryPoint (fastPair.wave n x) = boundaryPoint (fastCircle.wave n x.1) *
      boundaryPoint (fastCircle.wave n x.2) := by
  change boundaryPoint (n • (x.1+x.2)) = boundaryPoint (n • x.1) * boundaryPoint (n • x.2)
  rw [smul_add]
  simp only [boundaryPoint,fourier_one,AddCircle.toCircle_add,Circle.coe_mul]

theorem pairLift_char (j k : ℤ) : PairLift (fun x => fourier j x.1 * fourier k x.2) := by
  filter_upwards [eventually_gt_atTop j.natAbs,eventually_gt_atTop k.natAbs] with n hj hk
  let r := (j+(n:ℤ)).toNat
  let s := (k+(n:ℤ)).toNat
  have hr : 0 < r := by unfold r; omega
  have hs : 0 < s := by unfold s; omega
  let X := fun i : Fin 2 => (MvPolynomial.X i : DiscTest)
  refine ⟨(X 0 ^ r - X 0 ^ n) * X 1 ^ s,?_,?_⟩
  · intro w hw
    have hn : n ≠ 0 := by omega
    rcases hw with h|h|h <;> simp [X,h,hr.ne',hs.ne',hn]
  · intro x
    have hh (u : Circle1) : boundaryPoint (fastCircle.wave n u) = fourier (n:ℤ) u :=
      (fastCircle_wave n u).trans (schFourier_nat _ _).symm
    rw [fastPair_wave,hh,hh]
    simp only [X,map_mul,map_sub,map_pow,MvPolynomial.eval_X,pairPoint,Matrix.cons_val_zero,
      Matrix.cons_val_one,← schFourier_nat,show (r:ℤ) = j+n by unfold r; omega,
      show (s:ℤ) = k+n by unfold s; omega,fourier_add]
    simp [fourier_apply] <;> ring

end
end PolydiscLean

