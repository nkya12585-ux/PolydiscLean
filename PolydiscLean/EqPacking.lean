import PolydiscLean.PackFinite
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem eq_packing (d : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Ω : Set (Torus d), MeasurableSet Ω →
      ∑' R : {i : SchIndex d // packBase i ⊆ Ω}, ENNReal.ofReal (schVolume R.val)^a ≤
        C * torusMeasure d Ω ^ a := by
  classical
  let q := Real.conjExponent a
  have hq : a.HolderConjugate q := Real.HolderConjugate.conjExponent ha
  have hp := zero_lt_one.trans ha
  refine ⟨(packCost d * packBound d q)^a,ENNReal.rpow_ne_top_of_nonneg hp.le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (packBound_finite d hq.symm.pos)),?_⟩
  intro Ω hΩ
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le,ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let e : {i : SchIndex d // packBase i ⊆ Ω} ↪ SchIndex d := ⟨Subtype.val,Subtype.val_injective⟩
  have h : ∀ i ∈ s.map e, packBase i ⊆ Ω := by
    intro i hi
    obtain ⟨R,_,rfl⟩ := mem_map.mp hi
    exact R.property
  simpa only [sum_map,e,Function.Embedding.coeFn_mk] using pack_finite ha hq hΩ _ h

end
end PolydiscLean
