import PolydiscLean.ProfileBand
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

theorem LevelBand.widen {B a b c : ℕ} {f : Torus2 → ℝ} {x : ℝ}
    (h : LevelBand B a b f x) (hB : 1 ≤ B) (hab : a ≤ b) (hbc : b ≤ c) :
    LevelBand B a c f x := by
  simpa using h.mul (LevelBand.scalar hB hbc 1) hB hab

namespace PhaseProfile
variable (P : PhaseProfile)

def pathValue (B K i j : ℕ) (z : Torus2) :=
  P.F (treePhase (pathFreq B K i j) (pathFreq B K (2^K-1-i) j) z)

theorem path_product (B K i : ℕ) (z : Torus2) :
    ‖weight B K i P.c z‖ = ∏ j ∈ range K, P.pathValue B K i j z := by
  rw [weight,norm_prod,← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [P.eval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.bounds _).1]
  rfl

theorem path_moment_band {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i n : ℕ) :
    LevelBand B 0 (pathRank K i n)
      (fun z => ∏ j ∈ range n, (P.pathValue B K i j z)^2 / 2) (P.moment ^ n) := by
  have hb' : 1 ≤ B := by omega
  induction n with
  | zero => simpa using LevelBand.scalar hb' (Nat.zero_le (pathRank K i 0)) 1
  | succ n ih =>
    simp_rw [prod_range_succ,pow_succ P.moment]
    have h : LevelBand B (pathRank K i n) (pathRank K i n+1)
        (fun z => (P.pathValue B K i n z)^2 / 2) P.moment := by
      unfold pathValue
      rw [show pathFreq B K i n = (B : ℤ) ^ pathRank K i n by simp [pathFreq]]
      exact P.square_band hb _ _
    exact (ih.mul h hb' (Nat.zero_le _)).widen hb' (Nat.zero_le _) (path_strict K i n)

theorem path_second_moment {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i : ℕ) :
    (∫ z, ‖weight B K i P.c z‖ * (‖weight B K i P.c z‖ / 2^K) ∂haar2) =
      P.moment ^ K := by
  have h := (P.path_moment_band hb K i K).mean
  simp_rw [prod_div_distrib,prod_const,card_range,Finset.prod_pow] at h
  simp_rw [P.path_product]
  simpa only [sq,← mul_div_assoc] using h

theorem path_mean {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i : ℕ) :
    (∫ z, ‖weight B K i P.c z‖ ∂haar2) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp_rw [← weight_eq_norm_real K i P.c P.bound]
  exact normalized hb K i P.c P.dc

theorem path_weight_deficit {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i : ℕ) :
    (∫ z, ‖weight B K i P.c z‖ * (1 - ‖weight B K i P.c z‖ / 2^K) ∂haar2) =
      1 - P.moment ^ K := by
  have hw : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
  simp_rw [mul_sub,mul_one]
  erw [integral_sub (hw.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hw.norm.mul (hw.norm.div_const ((2:ℝ)^K))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),P.path_mean hb,P.path_second_moment hb]

end PhaseProfile
end
end PolydiscLean

