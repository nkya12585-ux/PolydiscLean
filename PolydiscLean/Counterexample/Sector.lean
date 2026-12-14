import PolydiscLean.Counterexample.TreeWeight
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section
variable {K D B : ℕ}
def variableWeight (B K i : ℕ) (c : Fin K → Digit D → ℂ) (z : Torus2) :=
  ∏ j : Fin K, ∑ m : Digit D, c j m *
    char2 (m.val * pathFreq B K i j) (-(m.val * pathFreq B K (2^K-1-i) j)) z

theorem variableExpansion (B K i : ℕ) (c : Fin K → Digit D → ℂ) (z : Torus2) :
    variableWeight B K i c z = ∑ n : Fin K → Digit D, (∏ j, c j (n j)) *
    char2 (wave (pathFreq B K i) (digits n) K)
      (-wave (pathFreq B K (2^K-1-i)) (digits n) K) z := by
  unfold variableWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro n _
  rw [prod_mul_distrib,char_prod,sum_neg_distrib,wave_fin,wave_fin]

theorem variableFormula (B K i : ℕ) (c : Fin K → Digit D → ℂ) (a b : ℤ) :
    (∫ z, variableWeight B K i c z * char2 (-a) (-b) z ∂haar2) =
    ∑ n : Fin K → Digit D, (∏ j, c j (n j)) *
      ∫ z, char2 (wave (pathFreq B K i) (digits n) K - a)
        (-wave (pathFreq B K (2^K-1-i)) (digits n) K - b) z ∂haar2 := by
  simp_rw [variableExpansion, Finset.sum_mul, mul_assoc, char2_mul, sub_eq_add_neg]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun n _ => integral_const_mul _ _
  · intro n _
    exact (continuous_const.mul (char2_cont _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)


theorem wave_small (hB : 2*D+2 ≤ B) (K i : ℕ) (n : ℕ → ℤ) (hn : ∀ j, |n j| ≤ (D:ℤ))
    (r : ℕ) (hs : 2*|wave (pathFreq B K i) n K| < pathFreq B K i r) :
    ∀ j < K, r ≤ j → n j = 0 := by
  intro j hj hr
  by_contra h
  let S := (range K).filter fun t => n t ≠ 0
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj,h⟩
  have hS : S.Nonempty := ⟨j,hjS⟩
  let k := S.max' hS
  obtain ⟨hk,hne⟩ := mem_filter.mp (S.max'_mem hS)
  have lt : k < K := mem_range.mp hk
  have le : r ≤ k := hr.trans (S.le_max' j hjS)
  let w := pathFreq B K i
  have eq : wave w n K = wave w n (k+1) := by
    symm
    apply sum_subset (range_mono lt)
    intro t ht ho
    have z : n t = 0 := by
      by_contra ne
      have l : t ≤ k := S.le_max' t (mem_filter.mpr ⟨ht,ne⟩)
      exact ho (mem_range.mpr (Nat.lt_succ_of_le l))
    rw [z,zero_mul]
  have pos : ∀ j, 0 < w j := path_pos (by omega) K i
  have mono : Monotone w := monotone_nat_of_le_succ fun j => by
    have step : (2*(D:ℤ)+2)*w j ≤ w (j+1) := path_step hB K i j
    have := mul_nonneg (Int.natCast_nonneg D) (pos j).le
    linarith [pos j]
  change 2*|wave w n K| < w r at hs
  rw [eq] at hs
  unfold wave at hs
  have e := mono le
  have step : ∀ j, (2*(D:ℤ)+2)*w j ≤ w (j+1) := path_step hB K i
  rcases opposite_signs w w D (by omega) pos pos step step n hn k hne with a|a
  · linarith [a.1,le_abs_self (∑ j ∈ range (k+1), n j * w j)]
  · linarith [a.1,neg_le_abs (∑ j ∈ range (k+1), n j * w j)]

def trim (K r : ℕ) (c : Digit D → ℂ) (j : Fin K) (m : Digit D) : ℂ :=
  if j.val < r ∨ m.val = 0 then c m else 0

theorem trim_integral (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (a b : ℤ) (hs : 2*|a| < pathFreq B K i r ∨ 2*|b| < pathFreq B K (2^K-1-i) r) :
    (∫ z, weight B K i c z * char2 (-a) (-b) z ∂haar2) =
    ∫ z, variableWeight B K i (trim K r c) z * char2 (-a) (-b) z ∂haar2 := by
  rw [coefficient_formula, variableFormula]
  apply sum_congr rfl
  intro n _
  by_cases e : wave (pathFreq B K i) (digits n) K - a ≠ 0 ∨
      -wave (pathFreq B K (2^K-1-i)) (digits n) K - b ≠ 0
  · rw [haar_char2 e,mul_zero,mul_zero]
  push Not at e
  have hz : ∀ j < K, r ≤ j → digits n j = 0 := by
    rcases hs with h|h
    · apply wave_small hB K i _ (digit_bound n) r
      rw [sub_eq_zero.mp e.1]
      exact h
    · apply wave_small hB K (2^K-1-i) _ (digit_bound n) r
      rw [← abs_neg,sub_eq_zero.mp e.2]
      exact h
  congr 1
  apply prod_congr rfl
  intro j _
  unfold trim
  rw [if_pos]
  by_cases hj : j.val < r
  · exact Or.inl hj
  · right
    simpa [digits] using hz j j.isLt (le_of_not_gt hj)

theorem trim_factor (K r : ℕ) (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (j : Fin K) (h : r ≤ j.val) (x y : ℤ) (z : Torus2) :
    (∑ m : Digit D, trim K r c j m * char2 (m.val*x) (-(m.val*y)) z) = 1 := by
  rw [sum_eq_single (zeroDigit D)]
  · have z0 : (zeroDigit D).val = 0 := rfl
    simp only [trim,z0,or_true,if_true,hc,zero_mul,neg_zero,char2,fourier_zero,one_mul]
  · intro m _ hm
    have ne : m.val ≠ 0 := fun he => hm (Subtype.ext he)
    simp [trim,not_lt.mpr h,ne]
  · simp

end
end PolydiscLean
