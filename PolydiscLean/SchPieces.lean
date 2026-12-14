import PolydiscLean.SchDual
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section

theorem schConcave_le {ι : Type*} (w f : ι → ℝ≥0∞) (hw : ∑' i, w i ≤ 1)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∑' i, w i * f i ^ p ≤ (∑' i, w i * f i)^p := by
  have hi := (one_le_inv₀ hp).mpr hp'
  have h := schWeighted_tsum w (fun i => f i ^ p) hi
  have ht := ENNReal.rpow_le_rpow hw (sub_nonneg.mpr hi)
  rw [ENNReal.one_rpow] at ht
  have hh := h.trans (mul_le_mul' ht le_rfl)
  simp_rw [one_mul,← ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',ENNReal.rpow_one] at hh
  have he := ENNReal.rpow_le_rpow hh hp.le
  rwa [← ENNReal.rpow_mul,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at he

variable {ι κ E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}

theorem SchSingularBasis.unit_concave (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) :
    ∑' i, ‖⟪b i,x⟫_ℂ‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ (2*q) ≤ ‖T x‖ₑ ^ (2*q) := by
  have hw : ∑' i, ‖⟪b i,x⟫_ℂ‖ₑ ^ 2 ≤ 1 := by
    rw [schParseval,← ofReal_norm]
    exact pow_le_one₀ zero_le (by simpa using ENNReal.ofReal_le_ofReal hx)
  have h := schConcave_le _ (fun i => ‖T (b i)‖ₑ ^ 2) hw hq hl
  rw [hb.diagonal] at h
  simpa only [schPower_two_mul] using h

theorem SchSingularBasis.pieces (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1)
    {G : κ → Type} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]
    [∀ k, CompleteSpace (G k)] (P : ∀ k, E →L[ℂ] G k)
    (hp : ∀ x, ∑' k, ‖P k x‖ₑ ^ 2 = ‖x‖ₑ ^ 2)
    (hn : ∀ k y, ‖adjoint (P k) y‖ ≤ ‖y‖)
    {J : κ → Type} (c : ∀ k, HilbertBasis (J k) ℂ (G k)) :
    schSpectralPower T b (2*q) ≤
      ∑' k, schSpectralPower (T.comp (adjoint (P k))) (c k) (2*q) := by
  let f := fun i => ‖T (b i)‖ₑ ^ (2*q)
  have he (i : ι) : ∑' k, ‖P k (b i)‖ₑ ^ 2 * f i = f i := by
    rw [ENNReal.tsum_mul_right,hp,← ofReal_norm,b.orthonormal.1 i,ENNReal.ofReal_one,
      one_pow,one_mul]
  calc
    _ = ∑' i, ∑' k, ‖P k (b i)‖ₑ ^ 2 * f i := tsum_congr fun i => (he i).symm
    _ ≤ _ := by
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun k => ?_
      have ha (i) : ‖P k (b i)‖ₑ ^ 2 * f i =
          ∑' j, ‖⟪b i,adjoint (P k) (c k j)⟫_ℂ‖ₑ ^ 2 * f i := by
        simp_rw [adjoint_inner_right,ENNReal.tsum_mul_right,schParseval']
      simp_rw [ha]
      rw [ENNReal.tsum_comm]
      exact ENNReal.tsum_le_tsum fun j => hb.unit_concave hq hl
        ((hn k (c k j)).trans_eq ((c k).orthonormal.1 j))

end
end PolydiscLean
