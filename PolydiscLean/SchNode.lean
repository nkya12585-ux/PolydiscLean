import PolydiscLean.SchSzego
import PolydiscLean.WindowBlaschkeBounds
import Mathlib.Analysis.Real.Pi.Bounds
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def schDirection (i : DyadicIndex) := boundaryPoint (dyadicCenter i : Circle1)

def schNode (i : DyadicIndex) := windowNode (scaleWidth i.1) (schDirection i)

def schDenom (i : DyadicIndex) (z : ℂ) := 1 - conj (schNode i) * z

def schMobius (i : DyadicIndex) (z : ℂ) := (z - schNode i) / schDenom i z

def schFactorK (i : DyadicIndex) (z : ℂ) :=
  (Real.sqrt (1 - ‖schNode i‖ ^ 2) : ℂ) / schDenom i z

theorem schNode_norm (i : DyadicIndex) : ‖schNode i‖ = 1 - scaleWidth i.1 :=
  node_norm (scaleWidth_le_one _) (norm_boundaryPoint _)

theorem schNode_pos (i : DyadicIndex) : 0 < 1 - ‖schNode i‖ ^ 2 := by
  have h := scaleWidth_pos i.1
  have hl := scaleWidth_le_one i.1
  rw [schNode_norm]
  nlinarith

theorem schDenom_range {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) :
    scaleWidth i.1 ≤ ‖schDenom i z‖ ∧ ‖schDenom i z‖ ≤ 6 * scaleWidth i.1 := by
  have ht := scaleWidth_pos i.1
  have hl := scaleWidth_le_one i.1
  have h := norm_boundaryPoint (dyadicCenter i : Circle1)
  have hw := dyadicDisc_subset i hz.1
  refine ⟨window_denom_lower ht hl h (discWindow_depth hl hw).2,
    (window_denom_upper ht hl h (u := z)).trans ?_⟩
  linarith [discWindow_chord hl hw,mul_lt_mul_of_pos_right Real.pi_lt_four ht]

theorem schDenom_ne {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) :
    schDenom i z ≠ 0 := norm_pos_iff.mp ((scaleWidth_pos _).trans_le (schDenom_range hz).1)

theorem schFactorK_bound {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) :
    ‖schFactorK i z‖ ^ 2 ≤ 2 / scaleWidth i.1 := by
  have ht := scaleWidth_pos i.1
  have hd := (schDenom_range hz).1
  rw [schFactorK,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (schNode_pos i).le,schNode_norm,div_le_div_iff₀
      (pow_pos (ht.trans_le hd) 2) ht]
  nlinarith [pow_le_pow_left₀ ht.le hd 2,pow_pos ht 3]

theorem schMobius_bound {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) :
    ‖schMobius i z‖ ^ 2 ≤ 71 / 72 := by
  have ht := scaleWidth_pos i.1
  have hl := scaleWidth_le_one i.1
  obtain ⟨ha,hb⟩ := schDenom_range hz
  have h1 : scaleWidth i.1 ≤ 1 - ‖schNode i‖ ^ 2 := by rw [schNode_norm]; nlinarith
  have h2 : scaleWidth i.1 / 2 ≤ 1 - ‖z‖ ^ 2 := by
    nlinarith [(schDiscBand hz).1,norm_nonneg z]
  have he := blaschke_square_identity (schNode i) z
  change ‖schDenom i z‖ ^ 2 - _ = _ at he
  rw [schMobius,norm_div,div_pow,div_le_iff₀ (pow_pos (ht.trans_le ha) 2)]
  nlinarith [mul_le_mul h1 h2 (by positivity) (schNode_pos i).le,
    pow_le_pow_left₀ (norm_nonneg _) hb 2]

end
end PolydiscLean
