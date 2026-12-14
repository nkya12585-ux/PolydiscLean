import PolydiscLean.SchTerm
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schLocalBound (d : ℕ) (q : ℝ) :=
  ((2:ℝ≥0∞)^d)^q * ∑' a : Fin d → ℕ, ENNReal.ofReal (schRate a) ^ q

theorem schLocalBound_finite (d : ℕ) {q : ℝ} (hq : 0 < q) :
    schLocalBound d q ≠ ∞ := by
  let x := ENNReal.ofReal (71/72:ℝ)
  have hx : x < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have he (a : Fin d → ℕ) :
      ENNReal.ofReal (schRate a) ^ q = ∏ j, (x ^ q) ^ a j := by
    rw [schRate,ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.prod_rpow_of_nonneg hq.le]
    refine prod_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (by norm_num),← ENNReal.rpow_natCast_mul,
      mul_comm,ENNReal.rpow_mul_natCast]
  unfold schLocalBound
  simp_rw [he]
  rw [sch_geometric_pi d (fun _ => x ^ q)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by finiteness))
    (ENNReal.prod_ne_top fun _ _ => ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt (ENNReal.rpow_lt_one hx hq)).ne')

variable (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ] (R : SchIndex d)

theorem schMoved_power {q : ℝ} (hq : 0 < q) :
    (∑' a, ‖schMovedColumn μ R a‖ₑ ^ (2*q)) ≤ schLocalBound d q * schCellRatio μ R ^ q := by
  have h a := ENNReal.rpow_le_rpow (schMovedColumn_bound μ R a) hq.le
  simp_rw [schPower_two_mul,ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  rw [ENNReal.tsum_mul_left,schLocalBound]
  ac_rfl

theorem schMoved_mem : Memℓp (schMovedColumn μ R) 2 := by
  have ht : schCellRatio μ R ≠ ∞ := by
    rw [schCellRatio,div_eq_mul_inv]
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne')
  have h := schMoved_power μ R zero_lt_one
  simp only [mul_one,ENNReal.rpow_two,ENNReal.rpow_one] at h
  have hs := ne_top_of_le_ne_top (ENNReal.mul_ne_top (schLocalBound_finite d zero_lt_one) ht) h
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_pow,toReal_eNorm]
    using ENNReal.summable_toReal hs

def schMovedOp := schSynthesis (⟨_,schMoved_mem μ R⟩ :
  schSeq (Fin d → ℕ) (Lp ℂ 2 (μ.restrict (schCell R))))

theorem schMoved_basis (a : Fin d → ℕ) : schMovedOp μ R (schBasis a) = schMovedColumn μ R a := by
  rw [schMovedOp,schBasis,schSynthesis_single,one_smul]

theorem schMoved_rep : SchRepresents (schMovedOp μ R) (schMovedKernel R) := by
  apply schRepresents_of_basis
  intro a
  filter_upwards [ae_restrict_mem (measurableSet_schCell R),
    (schTerm_mem μ R a).coeFn_toLp] with w hw h
  rw [schMoved_basis,schMovedColumn,h,schMovedKernel,inner_smul_left,Complex.conj_conj,
    schKernel_basis (schMove_mem hw)]
  rfl

end
end PolydiscLean
open ContinuousLinearMap
open scoped InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E F ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schGram_norm {T U : E →L[ℂ] F}
    (h : T.comp (adjoint T) = U.comp (adjoint U)) (x : F) :
    ‖adjoint T x‖ = ‖adjoint U x‖ := by
  have he := congrArg (fun A : F →L[ℂ] F => ⟪x,A x⟫_ℂ) h
  simp only [comp_apply,← adjoint_inner_left T,← adjoint_inner_left U,
    inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact he

theorem schGram_bound {T U : E →L[ℂ] F}
    (h : T.comp (adjoint T) = U.comp (adjoint U))
    (ht : IsCompactOperator T) (hu : IsCompactOperator U)
    {b : HilbertBasis ι ℂ E} (hb : SchSingularBasis T b)
    (c : HilbertBasis κ ℂ E) {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) :
    schSpectralPower T b (2*q) ≤ schSpectralPower U c (2*q) := by
  obtain ⟨_,a,ha⟩ := schAdjoint_basis T ht
  obtain ⟨_,v,hv⟩ := schSingularBasis_exists U hu
  have hh : SchSingularBasis (adjoint U) a := by
    intro i
    have he := ha i
    rw [adjoint_adjoint,schGram_norm h] at he
    rw [adjoint_adjoint,← comp_apply,← h]
    exact he
  rw [hb.dual ha (by positivity)]
  have he : schSpectralPower (adjoint T) a (2*q) = schSpectralPower (adjoint U) a (2*q) := by
    simp only [schSpectralPower,← ofReal_norm,schGram_norm h]
  rw [he,← hv.dual hh (by positivity)]
  exact hv.concave c hq hl

end
end PolydiscLean

