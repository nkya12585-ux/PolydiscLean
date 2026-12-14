import PolydiscLean.Counterexample.FourierEstimate
open MeasureTheory
namespace PolydiscLean
noncomputable section

inductive TreeBand (l r : ℤ) : (Torus2 → ℂ) → ℂ → Prop
  | atom (a b : ℤ) (c : ℂ) (hd : l ∣ a) (hb : |a| ≤ r-l) (hz : a = 0 → b = 0) :
      TreeBand l r (fun z => c * char2 a b z) (if a = 0 then c else 0)
  | add {f g : Torus2 → ℂ} {x y : ℂ} (hf : TreeBand l r f x) (hg : TreeBand l r g y) :
      TreeBand l r (fun z => f z + g z) (x+y)

namespace TreeBand
variable {l m r : ℤ} {f g : Torus2 → ℂ} {x y : ℂ}

theorem scalar (h : l ≤ r) (c : ℂ) : TreeBand l r (fun _ => c) c := by
  simpa only [char2,fourier_zero,mul_one,ite_true] using
    atom (l := l) (r := r) 0 0 c (dvd_zero _) (by simpa using sub_nonneg.mpr h) (fun _ => rfl)

theorem continuous (h : TreeBand l r f x) : Continuous f := by
  induction h with
  | atom a b c _ _ _ => exact continuous_const.mul (char2_cont a b)
  | add _ _ h k => exact h.add k

theorem mean (h : TreeBand l r f x) : (∫ z, f z ∂haar2) = x := by
  induction h with
  | atom a b c _ _ hz =>
    rw [integral_const_mul]
    by_cases ha : a = 0
    · rw [if_pos ha,hz ha,ha,char2_origin,mul_one]
    · rw [if_neg ha,haar_char2 (Or.inl ha),mul_zero]
  | add h k ih ik =>
    rw [integral_add (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),ih,ik]

theorem scale (h : TreeBand l r f x) (c : ℂ) : TreeBand l r (fun z => c * f z) (c*x) := by
  induction h with
  | atom a b d hd hb hz =>
    simpa only [mul_ite,mul_zero,mul_assoc] using atom a b (c*d) hd hb hz
  | add _ _ ih ik =>
    simp_rw [mul_add]
    exact ih.add ik

theorem sub (hf : TreeBand l r f x) (hg : TreeBand l r g y) :
    TreeBand l r (fun z => f z - g z) (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem join (hf : TreeBand l m f x) (hg : TreeBand m r g y)
    (hl : 0 < l) (hd : l ∣ m) : TreeBand l r (fun z => f z * g z) (x*y) := by
  induction hf with
  | add _ _ ih ik =>
    simp_rw [add_mul]
    exact ih.add ik
  | atom a b c ha ba za =>
    induction hg with
    | add _ _ ih ik =>
      simp_rw [mul_add]
      exact ih.add ik
    | atom u v w hu bu zu =>
      have hzero : a + u = 0 ↔ a = 0 ∧ u = 0 := by
        constructor
        · intro h
          by_cases he : u = 0
          · exact ⟨by omega,he⟩
          have hle : m ≤ |u| := Int.le_of_dvd (abs_pos.mpr he) (by
            rcases le_total 0 u with h|h
            · rwa [abs_of_nonneg h]
            · rwa [abs_of_nonpos h,dvd_neg])
          rw [show a = -u by omega,abs_neg] at ba
          omega
        · omega
      have he := atom (l := l) (r := r) (a+u) (b+v) (c*w) (dvd_add ha (hd.trans hu))
        ((abs_add_le _ _).trans (by omega)) (fun h => by
          rw [za (hzero.mp h).1,zu (hzero.mp h).2,add_zero])
      have hm (z : Torus2) : c * char2 a b z * (w * char2 u v z) =
          c*w * char2 (a+u) (b+v) z := by rw [← char2_mul]; ring
      simp_rw [hm]
      by_cases ha0 : a = 0 <;> by_cases hu0 : u = 0 <;> simpa [hzero,ha0,hu0] using he

end TreeBand
end
end PolydiscLean

