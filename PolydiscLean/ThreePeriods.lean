import PolydiscLean.MaximalInterval
open MeasureTheory Set AddCircle
open scoped ENNReal
namespace PolydiscLean

theorem lift_one_period (F : Circle1 → ℝ≥0∞) (hF : Measurable F) (a : ℝ) :
    (∫⁻ y in Ioc a (a+1), F (y : Circle1) ∂volume) = ∫⁻ x, F x ∂haar1 := by
  have e : (volume : Measure Circle1) = haar1 := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  rw [← e]
  exact (UnitAddCircle.measurePreserving_mk a).lintegral_comp hF

theorem lift_three_periods (F : Circle1 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y in Ioc (-1:ℝ) 2, F (y : Circle1) ∂volume) ≤ 3 * ∫⁻ x, F x ∂haar1 := by
  have e : Ioc (-1:ℝ) 2 = Ioc (-1:ℝ) 0 ∪ (Ioc (0:ℝ) 1 ∪ Ioc (1:ℝ) 2) := by
    ext y
    simp only [mem_union, mem_Ioc]
    constructor <;> intro h
    · by_cases l : y ≤ 0
      · exact Or.inl ⟨h.1,l⟩
      by_cases k : y ≤ 1
      · exact Or.inr (Or.inl ⟨lt_of_not_ge l,k⟩)
      · exact Or.inr (Or.inr ⟨lt_of_not_ge k,h.2⟩)
    · rcases h with h|(h|h) <;> constructor <;> linarith [h.1,h.2]
  rw [e]
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ≥0∞ := fun y => F (y : Circle1)
  change (∫⁻ y in Ioc (-1:ℝ) 0 ∪ (Ioc 0 1 ∪ Ioc 1 2), f y ∂μ) ≤ _
  refine (lintegral_union_le (μ := μ) f _ _).trans ?_
  refine (add_le_add (le_refl (∫⁻ y in Ioc (-1:ℝ) 0, f y ∂μ)) (lintegral_union_le (μ := μ) f (Ioc 0 1) (Ioc 1 2))).trans ?_
  have a := lift_one_period F hF (-1)
  have b := lift_one_period F hF 0
  have c := lift_one_period F hF 1
  norm_num at a b c
  dsimp only [f,μ]
  rw [a,b,c]
  simp only [show (3:ℝ≥0∞)=1+(1+1) by norm_num,add_mul,one_mul,le_rfl]
end PolydiscLean
