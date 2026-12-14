import PolydiscLean.EvenOrthogonal
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

inductive TrigBand (P : ℤ → ℤ → Prop) : (Torus2 → ℂ) → Prop
  | zero : TrigBand P (fun _ => 0)
  | atom (a b : ℤ) (c : ℂ) (h : P a b) : TrigBand P (fun x => c * char2 a b x)
  | add {f g} (hf : TrigBand P f) (hg : TrigBand P g) : TrigBand P (fun x => f x + g x)

namespace TrigBand
variable {P Q S : ℤ → ℤ → Prop} {f g : Torus2 → ℂ}

theorem cont (h : TrigBand P f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | atom a b c _ => exact continuous_const.mul (char2_cont a b)
  | add _ _ h k => exact h.add k

theorem mono (h : TrigBand P f) (hp : ∀ a b, P a b → Q a b) : TrigBand Q f := by
  induction h with
  | zero => exact .zero
  | atom a b c h => exact .atom _ _ _ (hp _ _ h)
  | add _ _ h k => exact .add h k

theorem scale (h : TrigBand P f) (c : ℂ) : TrigBand P (fun x => c*f x) := by
  induction h with
  | zero => simpa using (zero (P := P))
  | atom a b d h => simpa only [mul_assoc] using atom a b (c*d) h
  | add _ _ h k => simp_rw [mul_add]; exact .add h k

theorem mul (h : TrigBand P f) (k : TrigBand Q g)
    (hs : ∀ a b c d, P a b → Q c d → S (a+c) (b+d)) :
    TrigBand S (fun x => f x * g x) := by
  induction h with
  | zero => simpa using (zero (P := S))
  | add _ _ h k => simp_rw [add_mul]; exact .add h k
  | atom a b c ha =>
    induction k with
    | zero => simpa using (zero (P := S))
    | add _ _ h k => simp_rw [mul_add]; exact .add h k
    | atom i j d hi =>
      convert atom (a+i) (b+j) (c*d) (hs _ _ _ _ ha hi) using 1
      funext x
      rw [← char2_mul]
      ring

theorem pow (h : TrigBand P f) (k : ℕ)
    (hs : ∀ a b c d, P a b → P c d → P (a+c) (b+d)) :
    TrigBand P (fun x => f x^(k+1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simp_rw [pow_succ _ (k+1)]; exact ih.mul h hs

theorem star (h : TrigBand P f) (hs : ∀ a b, P a b → Q (-a) (-b)) :
    TrigBand Q (fun x => conj (f x)) := by
  induction h with
  | zero => simpa using (zero (P := Q))
  | add _ _ h k => simp_rw [map_add]; exact .add h k
  | atom a b c ha =>
    simpa only [char2,fourier_neg,map_mul] using atom (-a) (-b) (conj c) (hs _ _ ha)

theorem mean_zero (h : TrigBand P f) (hs : ¬ P 0 0) : (∫ x, f x ∂haar2) = 0 := by
  induction h with
  | zero => simp
  | atom a b c ha =>
    have hh : a ≠ 0 ∨ b ≠ 0 := by by_contra! hh; rw [hh.1,hh.2] at ha; exact hs ha
    rw [integral_const_mul,haar_char2 hh,mul_zero]
  | add h k ih ik =>
    rw [integral_add (h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (k.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),ih,ik,add_zero]

end TrigBand
end
end PolydiscLean

