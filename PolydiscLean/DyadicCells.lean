import PolydiscLean.WindowCover
open Set
namespace PolydiscLean
noncomputable section
def dyadicCellLift (n : ℕ) (k : ℤ) : Set (ℝ × ℝ) :=
  dyadicArcLift n k ×ˢ Ioc (((2:ℝ)⁻¹^n)/2) ((2:ℝ)⁻¹^n)

theorem dyadic_cell_exists {x d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ n k, (x,d) ∈ dyadicCellLift n k := by
  obtain ⟨n,lo,hi⟩ := mesh_bounds hd hd1
  let h := (2:ℝ)⁻¹^n
  have hh : 0 < h := by unfold h; positivity
  let k := ⌊x/h⌋
  refine ⟨n,k,⟨?_,?_⟩⟩
  · change (k:ℝ)*h ≤ x ∧ x < ((k+1:ℤ):ℝ)*h
    push_cast
    exact ⟨(le_div_iff₀ hh).mp (Int.floor_le _), (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩
  · exact ⟨by linarith,lo⟩

theorem dyadic_cell_scale_unique {x d : ℝ} {n m : ℕ} {k l : ℤ}
    (hn : (x,d) ∈ dyadicCellLift n k) (hm : (x,d) ∈ dyadicCellLift m l) : n = m := by
  have step {i j : ℕ} (h : i < j) : (2:ℝ)⁻¹ ^ j ≤ (2:ℝ)⁻¹ ^ i / 2 := by
    have ee : (2:ℝ)⁻¹ ^ (i+1) = (2:ℝ)⁻¹^i / 2 := by rw [pow_succ,div_eq_mul_inv]
    rw [← ee]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  rcases lt_trichotomy n m with e|e|e
  · exact ((hm.2.2.trans (step e)).not_gt hn.2.1).elim
  · exact e
  · exact ((hn.2.2.trans (step e)).not_gt hm.2.1).elim
end
end PolydiscLean
