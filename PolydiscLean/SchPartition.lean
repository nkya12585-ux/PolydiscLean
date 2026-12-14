import PolydiscLean.SchComparison
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schLift_bounds (i : DyadicIndex) {a : ℝ} (ha : a ∈ dyadicArcLift i.1 i.2.val) :
    a ∈ Ico (0:ℝ) (0+1) := by
  simp only [dyadicArcLift,mem_Ico,Int.cast_natCast,Int.cast_add,Int.cast_one] at ha
  refine ⟨(by positivity : (0:ℝ) ≤ i.2.val*(2:ℝ)⁻¹^i.1).trans ha.1,ha.2.trans_le ?_⟩
  rw [inv_pow,← div_eq_mul_inv,zero_add,div_le_one (by positivity)]
  exact_mod_cast i.2.isLt

def schArg (u : Circle1) := (AddCircle.measurableEquivIco (1:ℝ) 0 u).val

theorem schBase_iff (i : DyadicIndex) (u : Circle1) :
    u ∈ dyadicBase i ↔ schArg u ∈ dyadicArcLift i.1 i.2.val := by
  have h : (schArg u : Circle1) = u :=
    (AddCircle.measurableEquivIco (1:ℝ) 0).symm_apply_apply u
  constructor
  · rintro ⟨a,ha,he⟩
    have hu : schArg u ∈ Ico (0:ℝ) (0+1) := (AddCircle.measurableEquivIco (1:ℝ) 0 u).property
    rwa [(AddCircle.coe_eq_coe_iff_of_mem_Ico hu (schLift_bounds i ha)).mp (h.trans he.symm)]
  · exact fun hu => ⟨_,hu,h⟩

theorem schBase_unique {i j : DyadicIndex} {u : Circle1}
    (hi : u ∈ dyadicBase i) (hj : u ∈ dyadicBase j) (he : i.1 = j.1) : i = j := by
  obtain ⟨n,k⟩ := i
  obtain ⟨m,l⟩ := j
  change n = m at he
  subst m
  rw [schBase_iff] at hi hj
  simp only [dyadicArcLift,mem_Ico,Int.cast_natCast,Int.cast_add,Int.cast_one] at hi hj
  have hp : 0 < (2:ℝ)⁻¹^n := by positivity
  have ha : (k.val:ℝ) < l.val + 1 := lt_of_mul_lt_mul_right (hi.1.trans_lt hj.2) hp.le
  have hb : (l.val:ℝ) < k.val + 1 := lt_of_mul_lt_mul_right (hj.1.trans_lt hi.2) hp.le
  have h₁ : k.val < l.val + 1 := by exact_mod_cast ha
  have h₂ : l.val < k.val + 1 := by exact_mod_cast hb
  rw [show k = l from Fin.ext (by omega)]

theorem schDisc_iff (i : DyadicIndex) (z : ℂ) :
    z ∈ dyadicDisc i ↔ (discAngle z : Circle1) ∈ dyadicBase i ∧
      1-scaleWidth i.1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨⟨x,r⟩,⟨hx,hr⟩,e⟩
    change r ∈ Icc (1-scaleWidth i.1) 1 at hr
    have hr0 := (sub_nonneg.mpr (scaleWidth_le_one _)).trans hr.1
    have en : ‖z‖ = r := by
      rw [← e]
      simp [show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _,abs_of_nonneg hr0]
    refine ⟨?_,by rw [en]; exact hr⟩
    by_cases hz : z = 0
    · rw [hz] at en ⊢
      have hs : 1 ≤ scaleWidth i.1 := by linarith [norm_zero (E := ℂ),hr.1]
      obtain ⟨n,k⟩ := i
      have hn : n = 0 := by
        by_contra hn
        exact (not_lt_of_ge hs) (pow_lt_one₀ (by norm_num) (by norm_num) hn)
      subst n
      have hk : k = 0 := by fin_cases k; rfl
      subst k
      refine ⟨0,?_,?_⟩
      · norm_num [dyadicArcLift]
      · simp [discAngle]
    · have h : (discAngle z : Circle1) = x := by
        apply boundaryPoint_injective
        apply mul_left_cancel₀ (show (‖z‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hz)
        rw [disc_polar_reconstruction,en]
        exact e.symm
      rw [h]
      exact hx
  · rintro ⟨ha,hr⟩
    exact ⟨((discAngle z : Circle1),‖z‖),⟨ha,hr⟩,disc_polar_reconstruction z⟩

theorem measurableSet_dyadicDisc (i : DyadicIndex) : MeasurableSet (dyadicDisc i) := by
  have hm : Measurable (fun z => schArg (discAngle z : Circle1)) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1:ℝ) 0).measurable.comp
      (AddCircle.measurable_mk'.comp measurable_discAngle))
  rw [show dyadicDisc i = {z | schArg (discAngle z : Circle1) ∈ dyadicArcLift i.1 i.2.val ∧
    ‖z‖ ∈ Icc (1-scaleWidth i.1) 1} from by ext z; rw [schDisc_iff,schBase_iff]; rfl]
  exact (measurableSet_Ico.preimage hm).inter (measurableSet_Icc.preimage measurable_norm)

end
end PolydiscLean

