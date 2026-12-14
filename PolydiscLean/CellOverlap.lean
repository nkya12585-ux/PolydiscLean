import PolydiscLean.CellAverage
open Metric Set
namespace PolydiscLean
theorem cell_band {w z : ℂ} {t : ℝ} (hz : t/2 < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ t)
    (hw : w ∈ ball z (t/8)) :
    3*t/8 < 1-‖w‖ ∧ 1-‖w‖ < 9*t/8 := by
  rw [mem_ball,dist_eq_norm] at hw
  have h := abs_norm_sub_norm_le w z
  obtain ⟨l,r⟩ := abs_le.mp (h.trans hw.le)
  first
  | constructor <;> linarith [hz.1,hz.2]
  | have h := abs_lt.mp ((abs_norm_sub_norm_le w z).trans_lt hw)
    constructor <;> linarith [hz.1,hz.2,h.1,h.2]

theorem dyadic_two_scales {n m : ℕ} {d : ℝ}
    (hn : 3*((2:ℝ)⁻¹^n)/8 < d ∧ d < 9*((2:ℝ)⁻¹^n)/8)
    (hm : 3*((2:ℝ)⁻¹^m)/8 < d ∧ d < 9*((2:ℝ)⁻¹^m)/8) :
    n ≤ m+1 ∧ m ≤ n+1 := by
  have key (i j : ℕ)
      (hi : 3*((2:ℝ)⁻¹^i)/8 < d) (hj : d < 9*((2:ℝ)⁻¹^j)/8) :
      j ≤ i+1 := by
    by_contra! h
    have p : (2:ℝ)⁻¹^j ≤ (2:ℝ)⁻¹^(i+2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    rw [pow_add] at p
    norm_num at p
    linarith
  exact ⟨key m n hm.1 hn.2,key n m hn.1 hm.2⟩
end PolydiscLean
