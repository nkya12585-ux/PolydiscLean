import PolydiscLean.SchSample
open Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schIndexEquiv (d : ℕ) : (Σ k : Fin d → ℕ, SchOffset k) ≃ SchIndex d where
  toFun p := schAt p.1 p.2
  invFun R := ⟨fun j => (R j).1,fun j => (R j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def schNumber (i : DyadicIndex) : ℕ := (2^i.1-1) + i.2.val

theorem schNumber_bijective : Function.Bijective schNumber := by
  have lo (i : DyadicIndex) : 2^i.1 ≤ schNumber i + 1 := by unfold schNumber; omega
  have hi (i : DyadicIndex) : schNumber i + 1 < 2^(i.1+1) := by
    rw [pow_succ]
    unfold schNumber
    have := i.2.isLt
    omega
  constructor
  · rintro ⟨m,a⟩ ⟨n,b⟩ h
    have h1 : 2^m < (2:ℕ)^(n+1) := (lo ⟨m,a⟩).trans_lt (by rw [h]; exact hi ⟨n,b⟩)
    have h2 : 2^n < (2:ℕ)^(m+1) := (lo ⟨n,b⟩).trans_lt (by rw [← h]; exact hi ⟨m,a⟩)
    rw [Nat.pow_lt_pow_iff_right (by decide)] at h1 h2
    have hm : m = n := by omega
    subst n
    simp only [schNumber,Nat.add_left_cancel_iff] at h
    rw [Fin.ext h]
  · intro n
    let m := Nat.log 2 (n+1)
    have h1 : 2^m ≤ n+1 := Nat.pow_log_le_self _ (by omega)
    have h2 : n+1 < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h2
    have h0 : 0 < (2:ℕ)^m := by positivity
    refine ⟨⟨m,⟨n+1-2^m,by omega⟩⟩,?_⟩
    simp only [schNumber]
    omega

def schFrequency (k : Fin d → ℕ) (u : SchOffset k) (j : Fin d) :=
  (2^k j-1) + (u j).val

def schFrequencyEquiv (d : ℕ) : (Σ k : Fin d → ℕ, SchOffset k) ≃ (Fin d → ℕ) :=
  (schIndexEquiv d).trans (Equiv.piCongrRight fun _ => Equiv.ofBijective _ schNumber_bijective)

def schBin (k : Fin d → ℕ) (j : Fin d) : ℕ := 2^k j-1

def schOffsetFinset (k : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  univ.map ⟨fun u : SchOffset k => fun j => (u j).val,
    fun _ _ h => funext fun j => Fin.ext (congrFun h j)⟩

theorem schFrequency_sum (f : (Fin d → ℕ) → ℝ≥0∞) :
    ∑' a, f a = ∑' k : Fin d → ℕ, ∑ a ∈ schOffsetFinset k, f (schBin k + a) := by
  rw [← (schFrequencyEquiv d).tsum_eq f,ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [tsum_fintype,schOffsetFinset,sum_map]
  rfl

theorem schIndex_sum (f : SchIndex d → ℝ≥0∞) :
    ∑' R, f R = ∑' n : Fin d → ℕ, ∑ u : SchOffset n, f (schAt n u) := by
  rw [← (schIndexEquiv d).tsum_eq f,ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_fintype _

end
end PolydiscLean
