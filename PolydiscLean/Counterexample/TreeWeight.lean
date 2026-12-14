import PolydiscLean.Counterexample.HaarCharacter
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section
abbrev Digit (D : ℕ) := ↥(Icc (-(D:ℤ)) (D:ℤ))
variable {K D B : ℕ}
def digits (n : Fin K → Digit D) (j : ℕ) : ℤ :=
  if h : j < K then (n ⟨j,h⟩).val else 0

theorem digit_bound (n : Fin K → Digit D) (j : ℕ) : |digits n j| ≤ (D:ℤ) := by
  unfold digits
  split
  · exact abs_le.mpr (mem_Icc.mp (Subtype.property _))
  · simp

def weight (B K i : ℕ) (c : Digit D → ℂ) (z : Torus2) :=
  ∏ j : Fin K, ∑ m : Digit D, c m *
    char2 (m.val * pathFreq B K i j) (-(m.val * pathFreq B K (2^K-1-i) j)) z

theorem char_prod {ι : Type} (s : Finset ι) (a b : ι → ℤ) (z : Torus2) :
    (∏ j ∈ s, char2 (a j) (b j) z) = char2 (∑ j ∈ s, a j) (∑ j ∈ s, b j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,char2,fourier_zero,one_mul]
  | @insert x s h ih => rw [prod_insert h,sum_insert h,sum_insert h,ih,char2_mul]

theorem wave_fin (w : ℕ → ℤ) (n : Fin K → Digit D) :
    wave w (digits n) K = ∑ j : Fin K, (n j).val * w j := by
  unfold wave
  rw [← Fin.sum_univ_eq_sum_range]
  simp [digits]

theorem expansion (B K i : ℕ) (c : Digit D → ℂ) (z : Torus2) :
    weight B K i c z = ∑ n : Fin K → Digit D, (∏ j, c (n j)) *
    char2 (wave (pathFreq B K i) (digits n) K)
      (-wave (pathFreq B K (2^K-1-i)) (digits n) K) z := by
  unfold weight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro n _
  rw [prod_mul_distrib,char_prod,sum_neg_distrib,wave_fin,wave_fin]

theorem coefficient_formula (B K i : ℕ) (c : Digit D → ℂ) (a b : ℤ) :
    (∫ z, weight B K i c z * char2 (-a) (-b) z ∂haar2) =
    ∑ n : Fin K → Digit D, (∏ j, c (n j)) *
      ∫ z, char2 (wave (pathFreq B K i) (digits n) K - a)
        (-wave (pathFreq B K (2^K-1-i)) (digits n) K - b) z ∂haar2 := by
  simp_rw [expansion, Finset.sum_mul, mul_assoc, char2_mul, sub_eq_add_neg]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun n _ => integral_const_mul _ _
  · intro n _
    exact (continuous_const.mul (char2_cont _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem weighted_orthogonal (h : 2*D+2 ≤ B) (K i : ℕ) (c : Digit D → ℂ)
    (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ z, weight B K i c z * char2 (-a) (-b) z ∂haar2) = 0 := by
  rw [coefficient_formula]
  apply sum_eq_zero
  intro n _
  rw [path_integral_zero h K i (digits n) (digit_bound n) a b ha hb, mul_zero]

def zeroDigit (D : ℕ) : Digit D := ⟨0, mem_Icc.mpr (by omega)⟩

theorem normalized (h : 2*D+2 ≤ B) (K i : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1) :
    (∫ z, weight B K i c z ∂haar2) = 1 := by
  have t := coefficient_formula B K i c 0 0
  simp only [neg_zero, sub_zero] at t
  have eq : ∀ z, char2 0 0 z = 1 := by intro z; simp only [char2,fourier_zero,one_mul]
  simp only [eq,mul_one] at t
  rw [t, sum_eq_single (fun _ => zeroDigit D)]
  · have zz : digits (fun _ : Fin K => zeroDigit D) = fun _ => 0 := by
      funext j
      simp [digits,zeroDigit]
    rw [zz]
    simp only [hc, prod_const_one, wave, zero_mul, sum_const_zero, neg_zero, char2_origin, one_mul]
  · intro n _ ne
    suffices u : wave (pathFreq B K i) (digits n) K ≠ 0 ∨
        -wave (pathFreq B K (2^K-1-i)) (digits n) K ≠ 0 by
      rw [haar_char2 u,mul_zero]
    by_contra! bad
    have zero := path_no_diagonal h K i _ (digit_bound n) bad.1.ge bad.2.ge
    apply ne
    funext j
    apply Subtype.ext
    simpa [digits,zeroDigit] using zero j j.isLt
  · simp

end
end PolydiscLean
