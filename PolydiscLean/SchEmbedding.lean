import PolydiscLean.SchColumns
import PolydiscLean.SchCompHilbert
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

abbrev schHardy (d : ℕ) := schSeq (Fin d → ℕ) ℂ

variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schMonomial_mem (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) (a : Fin d → ℕ) :
    MemLp (schMonomial a) 2 μ := by
  refine MemLp.of_bound (schMonomial_diff a).continuous.aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with w hw
  rw [schMonomial,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw j)

def schColumn (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) (a : Fin d → ℕ) : Lp ℂ 2 μ :=
  (schMonomial_mem hμ a).toLp _

theorem schColumn_sq (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) (a : Fin d → ℕ) :
    ‖schColumn hμ a‖ₑ ^ 2 = ∫⁻ w, ‖schMonomial a w‖ₑ ^ 2 ∂μ := by
  rw [schColumn,Lp.eNorm_toLp,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (schMonomial_diff a).continuous.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_two] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := schMonomial a) (μ := μ)
      (by norm_num : 0 < (2:ℝ≥0∞).toReal)).symm

def schBasis (a : Fin d → ℕ) : schHardy d := lp.single 2 a (1:ℂ)

def schExtends (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) (T : schHardy d →L[ℂ] Lp ℂ 2 μ) :=
  ∀ a, T (schBasis a) = schColumn hμ a

def schHS {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : schHardy d →L[ℂ] E) :=
  ∑' a, ‖T (schBasis a)‖ₑ ^ 2

theorem schHS_eq {hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}
    (h : schExtends hμ T) : schHS T = schHilbertSum μ := by
  refine tsum_congr fun a => ?_
  rw [h a,schColumn_sq]

theorem schHS_exists (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) :
    (∃ T : schHardy d →L[ℂ] Lp ℂ 2 μ,
      schExtends hμ T ∧ IsCompactOperator T ∧ schHS T ≠ ∞) ↔ schWindowSum μ 1 ≠ ∞ := by
  rw [← schHilbert_iff μ hμ]
  constructor
  · rintro ⟨T,h,_,ht⟩
    rwa [schHS_eq h] at ht
  intro hs
  have hm : Memℓp (schColumn hμ) 2 := by
    apply memℓp_gen
    have he : (∑' a, ‖schColumn hμ a‖ₑ ^ 2) ≠ ∞ := by
      simp_rw [schColumn_sq]
      exact hs
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_pow,toReal_enorm]
      using ENNReal.summable_toReal he
  let v : schSeq (Fin d → ℕ) (Lp ℂ 2 μ) := ⟨_,hm⟩
  have he : schExtends hμ (schSynthesis v) := by
    intro a
    rw [schBasis,schSynthesis_single,one_smul]
  exact ⟨_,he,schSynthesis_compact v,by rwa [schHS_eq he]⟩

end
end PolydiscLean

