import PolydiscLean.HardySigns
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mix_bound {p : ℝ} (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n)
    {G : ι → (Fin d → ℂ) → ℂ} {H : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc d))
    (hh : ∀ i, DifferentiableOn ℂ (H i) (polydisc m))
    (K : ℝ≥0∞) (ht : ∀ s, polyHardy p (mix H s) ≤ K * polyHardy p (mix G s)) :
    vectorHardy p H ≤ khLow p * khHigh n * K * vectorHardy p G := by
  let N : ℝ≥0∞ := Fintype.card (ι → Bool)
  have hnz : N ≠ 0 := by unfold N; positivity
  have hfin : N ≠ ∞ := by unfold N; finiteness
  have e := sum_le_sum (s := univ) (fun s _ => ht s)
  rw [← mul_sum] at e
  have a : N * vectorHardy p H ≤ N * (khLow p * khHigh n * K * vectorHardy p G) := by
    apply ((hardy_kh hp n hn hh).1.trans (mul_le_mul' le_rfl
      (e.trans (mul_le_mul' le_rfl (hardy_kh hp n hn hg).2)))).trans
    unfold N
    exact le_of_eq (by ac_rfl)
  have q := mul_le_mul' (le_refl N⁻¹) a
  rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hnz hfin,one_mul,one_mul] at q

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem apply_signs (J : X →ₗ[ℂ] ((Fin d → ℂ) → ℂ)) (x : ι → X) (s : ι → Bool) :
    J (∑ i, if s i then x i else -x i) = mix (fun i => J (x i)) s := by
  funext z
  rw [map_sum,Finset.sum_apply]
  unfold mix walk signed
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem eq_rand {p : ℝ} (hp : 0 < p)
    (J : X →ₗ[ℂ] ((Fin d → ℂ) → ℂ)) (L : Y →ₗ[ℂ] ((Fin m → ℂ) → ℂ))
    (T : X →ₗ[ℂ] Y) (K : ℝ≥0∞)
    (hg : ∀ x, DifferentiableOn ℂ (J x) (polydisc d))
    (hh : ∀ y, DifferentiableOn ℂ (L y) (polydisc m))
    (ht : ∀ x, polyHardy p (L (T x)) ≤ K * polyHardy p (J x)) (x : ι → X) :
    vectorHardy p (fun i => L (T (x i))) ≤
      khLow p * khHigh ⌈p/2⌉₊ * K * vectorHardy p (fun i => J (x i)) := by
  apply mix_bound hp _ (Nat.le_ceil _) (fun i => hg _) (fun i => hh _)
  intro s
  have e : T (∑ i, if s i then x i else -x i) = ∑ i, if s i then T (x i) else -T (x i) := by
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp
  rw [← apply_signs J x,← apply_signs L (fun i => T (x i)),← e]
  exact ht _
end
end PolydiscLean
