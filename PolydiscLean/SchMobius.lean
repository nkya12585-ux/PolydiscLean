import PolydiscLean.SchNode
open scoped ComplexConjugate InnerProductSpace
open Finset
namespace PolydiscLean
noncomputable section

theorem schMobius_identity {i : DyadicIndex} {z w : ℂ} (hz : z ∈ schDiscCell i)
    (hw : w ∈ schDiscCell i) :
    1 - schMobius i z * conj (schMobius i w) =
      (schFactorK i z * conj (schFactorK i w)) * (1-z*conj w) := by
  have hd := schDenom_ne hz
  have hd' : conj (schDenom i w) ≠ 0 := by simpa using schDenom_ne hw
  have hs : (Real.sqrt (1-‖schNode i‖^2) : ℂ)^2 = 1 - conj (schNode i) * schNode i := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (schNode_pos i).le,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.conj_mul',Complex.ofReal_pow]
  simp only [schMobius,schFactorK,map_div₀,Complex.conj_ofReal,map_sub]
  rw [div_mul_div_comm,div_mul_div_comm,← sq,hs]
  field_simp
  simp only [schDenom,map_sub,map_mul,map_one,Complex.conj_conj]
  ring

theorem schMobius_inv {i : DyadicIndex} {z w : ℂ} (hz : z ∈ schDiscCell i)
    (hw : w ∈ schDiscCell i) :
    schFactorK i z * conj (schFactorK i w) *
      (1 - schMobius i z * conj (schMobius i w))⁻¹ = (1-z*conj w)⁻¹ := by
  have hn {u : ℂ} (hu : u ∈ schDiscCell i) : schFactorK i u ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (schNode_pos i)).ne')
      (schDenom_ne hu)
  have hh := mul_ne_zero (hn hz) (show conj (schFactorK i w) ≠ 0 by simpa using hn hw)
  rw [schMobius_identity hz hw,mul_inv,← mul_assoc,mul_inv_cancel₀ hh,one_mul]

variable {d : ℕ}
def schMove (R : SchIndex d) (w : Fin d → ℂ) (j : Fin d) := schMobius (R j) (w j)
def schWeight (R : SchIndex d) (w : Fin d → ℂ) := ∏ j, schFactorK (R j) (w j)
def schMovedKernel (R : SchIndex d) (w : Fin d → ℂ) :=
  conj (schWeight R w) • schKernel (schMove R w)

theorem schMove_mem {R : SchIndex d} {w : Fin d → ℂ} (hw : w ∈ schCell R) :
    schMove R w ∈ polydisc d := by
  intro j
  change ‖schMobius (R j) (w j)‖ < 1
  nlinarith [schMobius_bound (hw j)]

theorem schMoved_inner {R : SchIndex d} {z w : Fin d → ℂ} (hz : z ∈ schCell R)
    (hw : w ∈ schCell R) :
    ⟪schMovedKernel R z,schMovedKernel R w⟫_ℂ = ⟪schKernel z,schKernel w⟫_ℂ := by
  have h {x : Fin d → ℂ} (hx : x ∈ schCell R) : x ∈ polydisc d := by
    intro j
    linarith [(schDiscBand (hx j)).1,scaleWidth_pos (R j).1]
  rw [schMovedKernel,schMovedKernel,inner_smul_left,inner_smul_right,Complex.conj_conj,
    schKernel_inner (schMove_mem hz) (schMove_mem hw),schKernel_inner (h hz) (h hw),
    ← mul_assoc,schWeight,schWeight,map_prod,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => schMobius_inv (hz j) (hw j)

end
end PolydiscLean
