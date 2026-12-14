import PolydiscLean.SchMobius
import PolydiscLean.SchRestriction
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schTerm (R : SchIndex d) (a : Fin d → ℕ) (w : Fin d → ℂ) :=
  schWeight R w * schMonomial a (schMove R w)

theorem schTerm_measurable (R : SchIndex d) (a : Fin d → ℕ) :
    Measurable (schTerm R a) := by
  unfold schTerm schWeight schMonomial schMove schMobius schFactorK schDenom
  fun_prop

def schRate (a : Fin d → ℕ) : ℝ := ∏ j, (71/72:ℝ) ^ (a j)

theorem schRate_pos (a : Fin d → ℕ) : 0 < schRate a := prod_pos fun _ _ => by positivity

theorem schTerm_sq {R : SchIndex d} {w : Fin d → ℂ} (hw : w ∈ schCell R)
    (a : Fin d → ℕ) :
    ‖schTerm R a w‖ ^ 2 ≤ 2^d / schVolume R * schRate a := by
  rw [schTerm,norm_mul,mul_pow,schWeight,norm_prod,← prod_pow,schMonomial,norm_prod,← prod_pow]
  apply mul_le_mul _ _ (by positivity) (div_nonneg (by positivity) (schVolume_pos _).le)
  · have h := prod_le_prod₀ (s := (univ : Finset (Fin d))) (fun j _ => sq_nonneg ‖schFactorK (R j) (w j)‖) (fun j _ => schFactorK_bound (hw j))
    simpa only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,schVolume] using h
  · refine prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => ?_
    rw [norm_pow,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (schMobius_bound (hw j)) _

variable (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ]
theorem schTerm_mem (R : SchIndex d) (a : Fin d → ℕ) :
    MemLp (schTerm R a) 2 (μ.restrict (schCell R)) := by
  refine MemLp.of_bound (schTerm_measurable R a).aestronglyMeasurable
    (Real.sqrt (2^d / schVolume R * schRate a)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with w hw
  exact Real.le_sqrt_of_sq_le (schTerm_sq hw a)

def schMovedColumn (R : SchIndex d) (a : Fin d → ℕ) :=
  (schTerm_mem μ R a).toLp _

theorem schMovedColumn_bound (R : SchIndex d) (a : Fin d → ℕ) :
    ‖schMovedColumn μ R a‖ₑ ^ 2 ≤
      (2:ℝ≥0∞)^d * schCellRatio μ R * ENNReal.ofReal (schRate a) := by
  rw [schLp_square]
  have he : (2:ℝ≥0∞)^d * schCellRatio μ R * ENNReal.ofReal (schRate a) =
      ∫⁻ _ in schCell R, ENNReal.ofReal (2^d / schVolume R * schRate a) ∂μ := by
    rw [setLIntegral_const,ENNReal.ofReal_mul (div_nonneg (by positivity) (schVolume_pos _).le),
      ENNReal.ofReal_div_of_pos (schVolume_pos _),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,schCellRatio,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  rw [he]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_schCell R),
    (schTerm_mem μ R a).coeFn_toLp] with w hw h
  rw [schMovedColumn,h,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (schTerm_sq hw a)

end
end PolydiscLean

