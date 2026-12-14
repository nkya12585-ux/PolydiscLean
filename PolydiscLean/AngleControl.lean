import PolydiscLean.TransportBounds
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

theorem finite_tail_torus (f : Torus2 → ℝ) (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ haar2 {x | R < |f x|} < ENNReal.ofReal η := by
  let E := fun n : ℕ => {x | (n:ℝ) < |f x|}
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hm : Antitone E := fun i j h x hx => lt_of_le_of_lt (Nat.cast_le.mpr h : (i:ℝ) ≤ j) hx
  have he : ⋂ n, E n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |f x|
    exact hn.asymm (mem_iInter.mp hx n)
  have ht := tendsto_measure_iInter_atTop (μ := haar2) (fun n => (hE n).nullMeasurableSet) hm
    ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop 0).and
    ((tendsto_order.mp ht).2 _ (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨n,by exact_mod_cast hn,h⟩

def AngleControl (H : PhaseData) (η R : ℝ) (S : Set Torus2) :=
  0 < R ∧ MeasurableSet S ∧ haar2.real S ≤ 2*η ∧
    ∀ b ∉ S, |phaseQ H.U H.V b.2 - 1| ≤ η ∧
      |H.angle H.U b.1 b.2| + |H.angle H.V b.1 b.2| ≤ R

theorem angle_control_exists {η : ℝ} (hη : 0 < η) :
    ∃ (H : PhaseData) (R : ℝ) (S : Set Torus2), AngleControl H η R S := by
  obtain ⟨H,hH⟩ := PhaseData.exists_good hη
  let f := fun b : Torus2 => |H.angle H.U b.1 b.2| + |H.angle H.V b.1 b.2|
  have hf : Measurable f :=
    (continuous_abs.measurable.comp (H.angle_measurable H.hu)).add
      (continuous_abs.measurable.comp (H.angle_measurable H.hv))
  obtain ⟨R,hR,ht⟩ := finite_tail_torus f hf hη
  let T := {x | η < |phaseQ H.U H.V x - 1|}
  have hm : MeasurableSet T := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (H.phaseQ_measurable.sub measurable_const))
  have hmp : MeasurePreserving Prod.snd haar2 haar1 := measurePreserving_snd
  let A : Set Torus2 := Prod.snd ⁻¹' T
  let E := {x | R < |f x|}
  have ha : haar2 A < ENNReal.ofReal η := (hmp.measure_preimage hm.nullMeasurableSet).trans_lt hH
  refine ⟨H,R,A ∪ E,hR,(hm.preimage measurable_snd).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)),?_,?_⟩
  · have h := (measure_union_le (μ := haar2) A E).trans (add_le_add ha.le ht.le)
    rw [← ENNReal.ofReal_add hη.le hη.le,← two_mul] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · intro b hb
    refine ⟨le_of_not_gt fun h => hb (Or.inl h),?_⟩
    exact (le_abs_self (f b)).trans (le_of_not_gt fun h => hb (Or.inr h))

end
end PolydiscLean
