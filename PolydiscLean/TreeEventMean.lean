import PolydiscLean.TreeSurvival
open MeasureTheory
namespace PolydiscLean
noncomputable section

def LevelBand (B a b : ℕ) (f : Torus2 → ℝ) (x : ℝ) :=
  TreeBand ((B : ℤ)^a) ((B : ℤ)^b) (fun z => (f z : ℂ)) (x : ℂ)

namespace LevelBand
variable {B a b c : ℕ} {f g : Torus2 → ℝ} {x y : ℝ}

theorem scalar (hB : 1 ≤ B) (hab : a ≤ b) (x : ℝ) :
    LevelBand B a b (fun _ => x) x :=
  TreeBand.scalar (pow_le_pow_right₀ (by exact_mod_cast hB) hab) _

theorem complement (h : LevelBand B a b f x) (hB : 1 ≤ B) (hab : a ≤ b) :
    LevelBand B a b (fun z => 1-f z) (1-x) := by
  have h₁ := scalar hB hab 1
  unfold LevelBand at *
  simpa only [Complex.ofReal_sub] using h₁.sub h

theorem mul (h : LevelBand B a b f x) (k : LevelBand B b c g y) (hB : 1 ≤ B)
    (hab : a ≤ b) : LevelBand B a c (fun z => f z * g z) (x*y) := by
  unfold LevelBand at *
  simpa only [Complex.ofReal_mul] using h.join k (pow_pos (by omega) _) (pow_dvd_pow _ hab)

theorem merge (h : LevelBand B a b f x) (k : LevelBand B b c g y) (hB : 1 ≤ B)
    (hab : a ≤ b) (hbc : b ≤ c) :
    LevelBand B a c (fun z => treeJoin (f z) (g z)) (treeJoin x y) :=
  ((h.complement hB hab).mul (k.complement hB hbc) hB hab).complement hB (hab.trans hbc)

theorem mean (h : LevelBand B a b f x) : (∫ z, f z ∂haar2) = x := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  exact TreeBand.mean h

end LevelBand

theorem preorder_left (d r i : ℕ) :
    preorder (d+1) r (2*i) = preorder d (r+1) i + 1 := by
  rw [preorder,show 2*i/2=i by omega,show 2*i%2=0 by omega,zero_mul,add_zero]

theorem preorder_right (d r i : ℕ) :
    preorder (d+1) r (2*i+1) = preorder d (r+1) i + 2^(r+1) := by
  rw [preorder,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega,one_mul]
  have h : 0 < 2^(r+1) := by positivity
  omega

theorem treeEvent_band {B K : ℕ} (hB : 1 ≤ B) (F : ℕ → ℕ → Torus2 → ℝ)
    (hF : ∀ d r i, d+r = K → LevelBand B (preorder d r i) (preorder d r i+1) (F d i) (1/2))
    (r d i : ℕ) (h : d+r = K) :
    LevelBand B (preorder d r i + 1) (preorder d r i + 2^(r+1) - 1)
      (treeEvent F r d i) (treeSurvival r) := by
  induction r generalizing d i with
  | zero =>
    rw [treeSurvival,show treeEvent F 0 d i = fun _ => 1 from rfl]
    exact LevelBand.scalar hB (by norm_num) _
  | succ r ih =>
    have hd : d+1+r = K := by omega
    have hj (j : ℕ) := (hF (d+1) r j hd).mul (ih (d+1) j hd) hB (Nat.le_succ _)
    have hl := hj (2*i)
    have hr := hj (2*i+1)
    rw [preorder_left] at hl
    rw [preorder_right] at hr
    have hp : 0 < 2^(r+1) := by positivity
    rw [show preorder d (r+1) i+1+2^(r+1)-1 = preorder d (r+1) i+2^(r+1) by omega] at hl
    rw [show preorder d (r+1) i+2^(r+1)+2^(r+1)-1 = preorder d (r+1) i+2^(r+1+1)-1 by rw [pow_succ _ (r+1)]; omega] at hr
    have hm := hl.merge hr hB (by omega) (by rw [pow_succ _ (r+1)]; omega)
    have he : treeSurvival (r+1) = treeJoin (1/2 * treeSurvival r) (1/2 * treeSurvival r) := by
      rw [treeSurvival,treeJoin]
      ring
    rw [he]
    exact hm

theorem treeEvent_mean {B K : ℕ} (hB : 1 ≤ B) (F : ℕ → ℕ → Torus2 → ℝ)
    (hF : ∀ d r i, d+r = K → LevelBand B (preorder d r i) (preorder d r i+1) (F d i) (1/2)) :
    (∫ z, treeEvent F K 0 0 z ∂haar2) ≤ 4 / (K+4 : ℝ) :=
  (treeEvent_band hB F hF K 0 0 (zero_add K)).mean.trans_le (treeSurvival_range K).2.2

end
end PolydiscLean

