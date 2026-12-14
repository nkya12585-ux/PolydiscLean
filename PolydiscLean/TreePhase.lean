import PolydiscLean.TreeEventMean
open MeasureTheory Finset AddCircle
namespace PolydiscLean
noncomputable section

def treePhase (x y : ℤ) (z : Torus2) : Circle1 := x • z.1 - y • z.2

theorem fourier_treePhase (n x y : ℤ) (z : Torus2) :
    fourier n (treePhase x y z) = char2 (n*x) (-(n*y)) z := by
  simp only [treePhase, char2, fourier_apply, sub_eq_add_neg, smul_add,smul_neg,
    ← mul_smul,neg_smul,toCircle_add,Circle.coe_mul]

theorem TreeBand.sum {l r : ℤ} (hle : l ≤ r) {ι : Type*} (s : Finset ι)
    (f : ι → Torus2 → ℂ) (x : ι → ℂ) (h : ∀ i ∈ s, TreeBand l r (f i) (x i)) :
    TreeBand l r (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TreeBand.scalar hle 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem treePhase_band {B : ℕ} (hB : 1 ≤ B) (a : ℕ) (y : ℤ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (n : ι → ℤ)
    (hn : ∀ i ∈ s, |n i| ≤ (B : ℤ)-1) (F : Circle1 → ℝ)
    (he : ∀ u, (F u : ℂ) = ∑ i ∈ s, c i * fourier (n i) u) :
    LevelBand B a (a+1) (fun z => F (treePhase ((B : ℤ)^a) y z)) (∫ u, F u ∂haar1) := by
  have hp : 0 < (B : ℤ)^a := pow_pos (by omega) _
  have hi (i) : Integrable (fun u : Circle1 => c i * fourier (n i) u) haar1 :=
    (continuous_const.mul (fourier (n i)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : (((∫ u, F u ∂haar1) : ℝ) : ℂ) = ∑ i ∈ s, if n i = 0 then c i else 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    by_cases h : n i = 0
    · simp [h,fourier_zero]
    · rw [if_neg h,haar_zero h,mul_zero]
  unfold LevelBand
  rw [hm]
  dsimp only
  simp_rw [he,fourier_treePhase]
  refine TreeBand.sum (pow_le_pow_right₀ (by omega) (Nat.le_succ _)) s
    (fun i z => c i * char2 (n i * (B : ℤ)^a) (-(n i * y)) z)
    (fun i => if n i = 0 then c i else 0) ?_
  intro i hi'
  have hb : |n i * (B : ℤ)^a| ≤ (B : ℤ)^(a+1) - (B : ℤ)^a := by
    rw [abs_mul,abs_of_pos hp,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (hn i hi') hp.le]
  have hz : n i * (B : ℤ)^a = 0 ↔ n i = 0 := by simp [mul_eq_zero,hp.ne']
  simp only [← hz]
  exact TreeBand.atom _ _ _ (dvd_mul_left _ _) hb (fun h => by rw [hz.mp h,zero_mul,neg_zero])

end
end PolydiscLean


