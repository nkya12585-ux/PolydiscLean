import PolydiscLean.SchSingular
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {ι κ E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schParseval (b : HilbertBasis ι ℂ E) (x : E) :
    ∑' i, ‖⟪b i,x⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h : HasSum (fun i => ‖⟪b i,x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,HilbertBasis.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (b.repr x)
  have he := ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable
  rw [h.tsum_eq] at he
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using he.symm

theorem schParseval' (b : HilbertBasis ι ℂ E) (x : E) :
    ∑' i, ‖⟪x,b i⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  simpa only [← ofReal_norm,norm_inner_symm x] using schParseval b x

theorem schSquare_dual (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) :
    schSpectralPower T b 2 = schSpectralPower (adjoint T) c 2 := by
  simp only [schSpectralPower,ENNReal.rpow_two]
  calc
    _ = ∑' i, ∑' j, ‖⟪T (b i),c j⟫_ℂ‖ₑ ^ 2 :=
      tsum_congr fun i => (schParseval' c _).symm
    _ = _ := by
      rw [ENNReal.tsum_comm]
      simp_rw [← adjoint_inner_right,schParseval]

theorem schSquare_eq (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E) :
    schSpectralPower T b 2 = schSpectralPower T c 2 := by
  obtain ⟨_,a,_⟩ := exists_hilbertBasis ℂ F
  exact (schSquare_dual T b a).trans (schSquare_dual T c a).symm

theorem SchSingularBasis.power_eq {T : E →L[ℂ] F}
    {b : HilbertBasis ι ℂ E} {c : HilbertBasis κ ℂ E}
    (hb : SchSingularBasis T b) (hc : SchSingularBasis T c) (r : ℝ) :
    schSpectralPower T b r = schSpectralPower T c r := by
  have he (i : ι) (j : κ) :
      ‖T (b i)‖ₑ ^ r * ‖⟪b i,c j⟫_ℂ‖ₑ ^ 2 =
      ‖T (c j)‖ₑ ^ r * ‖⟪b i,c j⟫_ℂ‖ₑ ^ 2 := by
    by_cases h : ⟪b i,c j⟫_ℂ = 0
    · simp [h]
    have hh := (adjoint_inner_left T (c j) (T (b i))).trans
      (adjoint_inner_right T (b i) (T (c j))).symm
    rw [hb i,hc j,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
    have hs := Complex.ofReal_injective (mul_right_cancel₀ h hh)
    have hn : ‖T (b i)‖ = ‖T (c j)‖ := by nlinarith [norm_nonneg (T (b i)),norm_nonneg (T (c j))]
    rw [← ofReal_norm,hn,ofReal_norm]
  calc
    _ = ∑' i, ∑' j, ‖T (b i)‖ₑ ^ r * ‖⟪b i,c j⟫_ℂ‖ₑ ^ 2 := by
      simp_rw [ENNReal.tsum_mul_left,schParseval',← ofReal_norm,b.orthonormal.1,
        ENNReal.ofReal_one,one_pow,mul_one]
      simp only [schSpectralPower,ofReal_norm]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      simp_rw [he,ENNReal.tsum_mul_left,schParseval,← ofReal_norm,c.orthonormal.1,
        ENNReal.ofReal_one,one_pow,mul_one]
      simp only [schSpectralPower,ofReal_norm]

end
end PolydiscLean

