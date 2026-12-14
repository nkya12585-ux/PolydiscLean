import PolydiscLean.Counterexample.FourierEstimate
import Mathlib.Analysis.SpecialFunctions.Exp
open Finset MeasureTheory
namespace PolydiscLean
noncomputable section

def treeRadius (t : ℝ) (M : ℕ) := Real.exp (-t / M)

theorem treeRadius_range {t : ℝ} (ht : 0 < t) {M : ℕ} (hm : 0 < M) :
    treeRadius t M ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ht)
    (by exact_mod_cast hm))⟩

theorem treeRadius_depth {t : ℝ} {M : ℕ} (hm : 0 < M) :
    M * (1 - treeRadius t M) ≤ t := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have h := Real.add_one_le_exp (-t / M)
  unfold treeRadius
  rw [mul_comm,← le_div_iff₀ hm']
  rw [neg_div] at h ⊢
  linarith

theorem treeRadius_cutoff {t : ℝ} (ht : 0 < t) {M L a : ℕ} (hm : 0 < M) (ha : L*M ≤ a) :
    treeRadius t M ^ a ≤ Real.exp (-t * L) := by
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have ha' : (L : ℝ)*M ≤ a := by exact_mod_cast ha
  unfold treeRadius
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hm']
  nlinarith [mul_le_mul_of_nonneg_left ha' ht.le]

def treeDamping (B K : ℕ) (t : ℝ) (i : ℕ) (u : ℕ × ℕ) : ℂ :=
  ((treeRadius t (freq B K 0 i) ^ u.1 * treeRadius t (revFreq B K 0 i) ^ u.2 : ℝ) : ℂ)

theorem treeDamping_bounds {B : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 < t)
    (K i : ℕ) (u : ℕ × ℕ) :
    ‖treeDamping B K t i u‖ ≤ 1 ∧ ∀ L : ℕ, ((u.1 : ℤ),(u.2 : ℤ)) ∉ freqWindow B L K i →
      ‖treeDamping B K t i u‖ ≤ Real.exp (-t * L) := by
  have hm : 0 < freq B K 0 i := pow_pos hB _
  have hn : 0 < revFreq B K 0 i := pow_pos hB _
  obtain ⟨hm0,hm1⟩ := treeRadius_range ht hm
  obtain ⟨hn0,hn1⟩ := treeRadius_range ht hn
  have ha := pow_le_one₀ hm0.le hm1.le (n := u.1)
  have hb := pow_le_one₀ hn0.le hn1.le (n := u.2)
  unfold treeDamping
  rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨mul_le_one₀ ha (by positivity) hb, fun L h => ?_⟩
  rw [mem_freqWindow_iff] at h
  by_cases hx : u.1 < L * freq B K 0 i
  · exact (mul_le_of_le_one_left (by positivity) ha).trans
      (treeRadius_cutoff ht hn (le_of_not_gt fun hy => h ⟨hx,hy⟩))
  · exact (mul_le_of_le_one_right (by positivity) hb).trans
      (treeRadius_cutoff ht hm (le_of_not_gt hx))

end
end PolydiscLean

