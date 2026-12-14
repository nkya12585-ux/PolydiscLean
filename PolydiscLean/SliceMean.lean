import PolydiscLean.LeafDepth
import PolydiscLean.Counterexample.Sector
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

theorem slice_mean {B K D : ℕ} (hb : 2*D+2 ≤ B) (i : ℕ) (c : Fin K → Digit D → ℂ)
    (hc : ∀ j, c j (zeroDigit D) = 1) (s : Circle1 → Torus2) (hs : Continuous s)
    (hz : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (∫ u, char2 a b (s u) ∂haar1) = 0) :
    (∫ u, variableWeight B K i c (s u) ∂haar1) = 1 := by
  simp_rw [variableExpansion]
  rw [integral_finsetSum]
  · rw [sum_eq_single (fun _ => zeroDigit D)]
    · have zz : digits (fun _ : Fin K => zeroDigit D) = fun _ => 0 := by
        funext j
        simp [digits,zeroDigit]
      rw [zz]
      simp [hc,wave,char2]
    · intro n _ ne
      have hw (j : ℕ) : wave (pathFreq B K j) (digits n) K ≠ 0 := by
        intro he
        have zero := no_diagonal _ _ (D:ℤ) (by omega) (path_pos (by omega : 0 < B) K j)
          (path_pos (by omega : 0 < B) K j) (path_step hb K j) (path_step hb K j)
          _ (digit_bound n) K he.ge (by rw [he,neg_zero])
        apply ne
        funext k
        apply Subtype.ext
        simpa [digits,zeroDigit] using zero k k.isLt
      rw [integral_const_mul,hz _ _ (hw _) (neg_ne_zero.mpr (hw _)),mul_zero]
    · simp
  · intro n _
    exact (continuous_const.mul ((char2_cont _ _).comp hs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

namespace PhaseProfile
variable (P : PhaseProfile)

def rest (B K i h : ℕ) (z : Torus2) :=
  ∏ j ∈ Ico h K, P.pathValue B K i j z

theorem rest_mean {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i h : ℕ)
    (s : Circle1 → Torus2) (hs : Continuous s)
    (hz : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (∫ u, char2 a b (s u) ∂haar1) = 0) :
    (∫ u, P.rest B K i h (s u) ∂haar1) = 1 := by
  let c : Fin K → Digit P.D → ℂ := fun j m =>
    if h ≤ j.val then P.c m else if m = zeroDigit P.D then 1 else 0
  have he (z : Torus2) : (P.rest B K i h z : ℂ) = variableWeight B K i c z := by
    have ht : Ico h K = (range K).filter (h ≤ ·) := by ext; simp [and_comm]
    rw [rest,ht,prod_filter,Complex.ofReal_prod,← Fin.prod_univ_eq_prod_range,variableWeight]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : h ≤ j.val
    · simp only [hj,if_true,c,pathValue]
      exact (P.eval _ _ _).symm
    · simp only [c,hj,if_false]
      rw [sum_eq_single (zeroDigit P.D)]
      · simp [zeroDigit,char2]
      · intro m _ hm
        rw [if_neg hm,zero_mul]
      · simp
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [he]
  exact slice_mean hb i c (by intro j; simp [c,P.dc]) s hs hz

end PhaseProfile
end
end PolydiscLean

