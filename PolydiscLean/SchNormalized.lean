import PolydiscLean.SchTest
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ] (S : Finset (SchIndex d))

def schNormalized := Measure.sum fun R : ↥S =>
  (schCellRatio μ R)⁻¹ • μ.restrict (schCell R)

theorem schNormalized_apply (A : Set (Fin d → ℂ)) (hA : MeasurableSet A) :
    schNormalized μ S A =
      ∑ R : ↥S, (schCellRatio μ R)⁻¹ * μ (A ∩ schCell R) := by
  rw [schNormalized,Measure.sum_apply _ hA,tsum_fintype]
  simp only [Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul]

theorem schNormalized_finite (hs : ∀ R ∈ S, 0 < schCellRatio μ R) :
    IsFiniteMeasure (schNormalized μ S) := by
  constructor
  rw [schNormalized_apply μ S _ MeasurableSet.univ]
  apply lt_top_iff_ne_top.mpr
  refine ENNReal.sum_ne_top.mpr fun R _ => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (hs R R.property).ne') (measure_ne_top _ _)

theorem schNormalized_open : ∀ᵐ z ∂schNormalized μ S, z ∈ polydisc d := by
  rw [ae_iff]
  change schNormalized μ S (polydisc d)ᶜ = 0
  rw [schNormalized_apply μ S _ (isOpen_polydisc d).measurableSet.compl]
  refine sum_eq_zero fun R _ => ?_
  rw [Set.disjoint_iff_inter_eq_empty.mp (show Disjoint (polydisc d)ᶜ (schCell R) from
    Set.disjoint_left.mpr fun _ h h' => h (schCell_open h')),measure_empty,mul_zero]

theorem schNormalized_ratio (hs : ∀ R ∈ S, 0 < schCellRatio μ R) (R : SchIndex d) :
    schCellRatio (schNormalized μ S) R = if R ∈ S then 1 else 0 := by
  have hz (U : ↥S) (hn : U.val ≠ R) :
      (schCellRatio μ U)⁻¹ * μ (schCell R ∩ schCell U) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp (show Disjoint (schCell R) (schCell U) from
      Set.disjoint_left.mpr fun _ h h' => hn (schCell_unique h' h)),measure_empty,mul_zero]
  rw [schCellRatio,schNormalized_apply μ S _ (measurableSet_schCell R)]
  split
  · next hr =>
    rw [sum_eq_single_of_mem (⟨R,hr⟩ : ↥S) (mem_univ _) (fun U _ hn =>
      hz U (fun e => hn (Subtype.ext e)))]
    simp only [Set.inter_self]
    rw [schCell_mass μ R,mul_left_comm,ENNReal.inv_mul_cancel (hs R hr).ne' (schRatio_finite R),
      mul_one,ENNReal.div_self (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne' ENNReal.ofReal_ne_top]
  · next hr =>
    rw [sum_eq_zero (fun U _ => hz U (fun h => hr (h ▸ U.property))),ENNReal.zero_div]

theorem schNormalized_sum (hs : ∀ R ∈ S, 0 < schCellRatio μ R) :
    schCellSum (schNormalized μ S) 2 = S.card := by
  rw [schCellSum,tsum_eq_sum (s := S) (fun R hr => by simp [schNormalized_ratio μ S hs,hr])]
  rw [sum_congr rfl (fun R (hr : R ∈ S) => show schCellRatio (schNormalized μ S) R ^ (2:ℝ) = 1 by
    rw [schNormalized_ratio μ S hs,if_pos hr,ENNReal.one_rpow])]
  simp

theorem schNormalized_integral (x : schHardy d) :
    schIntegralPower (schNormalized μ S) x =
      ∑ R : ↥S, (schCellRatio μ R)⁻¹ * schIntegralPower (μ.restrict (schCell R)) x := by
  simp only [schNormalized,schIntegralPower,lintegral_sum_measure,tsum_fintype,
    lintegral_smul_measure,smul_eq_mul]

end
end PolydiscLean

