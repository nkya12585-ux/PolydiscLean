import PolydiscLean.SchCount
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def schLayer (a : ℝ≥0∞) := (Set.Ioo (0:ℝ) a.toReal).indicator (fun _ => (1:ℝ≥0∞))

theorem schLayer_measurable (a : ℝ≥0∞) : Measurable (schLayer a) :=
  measurable_const.indicator measurableSet_Ioo

theorem schLayer_integral {a : ℝ≥0∞} (ha : a ≠ ∞) :
    ∫⁻ x, schLayer a x = a := by
  rw [schLayer,lintegral_indicator measurableSet_Ioo,setLIntegral_const,one_mul,Real.volume_Ioo,
    sub_zero,ENNReal.ofReal_toReal ha]

theorem schLayer_bound {α β : Type} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (hf : ∀ i, f i ≠ ∞) (hg : ∑' i, g i ≠ ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ t : ℝ≥0∞, 0 < t → ∀ (S : Finset α) (s : Finset β),
      (∀ i ∈ S, t < f i) → (∀ j ∉ s, g j ≤ t) → (S.card : ℝ≥0∞) ≤ C * s.card) :
    ∑' i, f i ≤ C * ∑' j, g j := by
  classical
  let J := Function.support g
  haveI : Countable J := (Summable.countable_support_ennreal hg).to_subtype
  have hgt (j) : g j ≠ ∞ := ne_top_of_le_ne_top hg (ENNReal.le_tsum (f := g) j)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have he (x : ℝ) : ∑ i ∈ S, schLayer (f i) x ≤ C * ∑' j : J, schLayer (g j) x := by
    by_cases hx : 0 < x
    · let t := ENNReal.ofReal x
      have ht : 0 < t := ENNReal.ofReal_pos.mpr hx
      let A := S.filter fun i => t < f i
      have hfin : {j | t < g j}.Finite :=
        (ENNReal.finite_const_le_of_tsum_ne_top hg ht.ne').subset fun j hj => show t ≤ g j from (show t < g j from hj).le
      let B := hfin.toFinset
      have hb (j) : j ∈ B ↔ t < g j := Set.Finite.mem_toFinset _
      have ha : ∑ i ∈ S, schLayer (f i) x = A.card := by
        rw [show (A.card:ℝ≥0∞) = ∑ _i ∈ A, (1:ℝ≥0∞) by simp]
        unfold A
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        simp only [schLayer,Set.indicator,Set.mem_Ioo,hx,true_and,t,
          ENNReal.ofReal_lt_iff_lt_toReal hx.le (hf i)]
      rw [ha]
      refine (h t ht A B (fun i hi => (mem_filter.mp hi).2)
        (fun j hj => le_of_not_gt fun hj' => hj ((hb j).mpr hj'))).trans ?_
      let e : ↥B → J := fun j => ⟨j.val,(ht.trans ((hb j).mp j.property)).ne'⟩
      have hi : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun u : ↥J => u.val) he)
      apply mul_le_mul' le_rfl
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi (fun j : J => schLayer (g j) x))
      have h1 (j : ↥B) : schLayer (g (e j)) x = 1 :=
        Set.indicator_of_mem (show x ∈ Set.Ioo 0 (g (e j)).toReal from ⟨hx,(ENNReal.ofReal_lt_iff_lt_toReal hx.le (hgt j)).mp
          ((hb j).mp j.property)⟩) (fun _ => (1:ℝ≥0∞))
      simp only [Function.comp_apply,h1,tsum_fintype,sum_const,card_univ,Fintype.card_coe,
        nsmul_eq_mul,mul_one,le_refl]
    · simp [schLayer,Set.indicator,hx]
  have hh := lintegral_mono (μ := volume) he
  rw [lintegral_finsetSum _ (fun i _ => schLayer_measurable (f i)),
    lintegral_const_mul' _ _ hC,lintegral_tsum (fun j => (schLayer_measurable _).aemeasurable)] at hh
  simp_rw [schLayer_integral (hf _),schLayer_integral (hgt _)] at hh
  exact hh.trans (mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun j => j ∈ J)) g))

end
end PolydiscLean


