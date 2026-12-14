import PolydiscLean.SchEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem schCompact_subseq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : schHardy d →L[ℂ] E) (ht : IsCompactOperator T)
    (e : ℕ → Fin d → ℕ) (hi : Function.Injective e) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => T (schBasis (e (ψ n)))) atTop (𝓝 0) := by
  obtain ⟨K,hK,hT⟩ := (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap
    zero_lt_one).mp ht
  have h (n : ℕ) : T (schBasis (e n)) ∈ K := by
    refine hT ⟨_,?_,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,schBasis,lp.norm_single (by norm_num),norm_one]
  obtain ⟨y,_,ψ,hψ,hy⟩ := hK.tendsto_subseq h
  let z := (ContinuousLinearMap.adjoint T) y
  have hs : Summable (fun a => ‖z a‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.memℓp z).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have hz := (hs.comp_injective (hi.comp hψ.injective)).tendsto_atTop_zero
  have he (n : ℕ) : ‖⟪T (schBasis (e (ψ n))), y⟫_ℂ‖ ^ 2 = ‖z (e (ψ n))‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,schBasis,lp.inner_single_left]
    simp [z]
  have hl : Tendsto (fun n => ‖z (e (ψ n))‖ ^ 2) atTop (𝓝 (‖⟪y,y⟫_ℂ‖ ^ 2)) := by
    simp_rw [← he]
    exact (hy.inner tendsto_const_nhds).norm.pow 2
  have hh := tendsto_nhds_unique hl hz
  have hy0 : y = 0 := by simpa using hh
  exact ⟨ψ,hψ,hy0 ▸ hy⟩

theorem schCompact_support {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
    {hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}
    (h : schExtends hμ T) (ht : IsCompactOperator T) : ∀ᵐ w ∂μ, w ∈ polydisc d := by
  have he (j : Fin d) : μ (schFace j) = 0 := by
    let e := fun n : ℕ => fun k : Fin d => if k = j then n else 0
    have hi : Function.Injective e := by
      intro a b h
      simpa [e] using congrFun h j
    have hm (n : ℕ) : μ (schFace j) ≤ ∫⁻ w, ‖schMonomial (e n) w‖ₑ ^ 2 ∂μ := by
      have h : MeasurableSet (schFace j) :=
        (measurableSet_polydiscCore d 1).inter
          (measurableSet_eq_fun (measurable_pi_apply j).norm measurable_const)
      rw [← lintegral_indicator_one h]
      refine lintegral_mono fun w => ?_
      by_cases hw : w ∈ schFace j
      · rw [indicator_of_mem hw,schMonomial,Finset.prod_eq_single j]
        · rw [← ofReal_norm,norm_pow,hw.2,one_pow,ENNReal.ofReal_one,one_pow]
          exact le_rfl
        · intro k _ hk
          simp [e,hk]
        · simp
      · rw [indicator_of_notMem hw]
        exact zero_le
    obtain ⟨ψ,_,hψ⟩ := schCompact_subseq T ht e hi
    have hl := (ENNReal.continuous_ofReal.tendsto _).comp (hψ.norm.pow 2)
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] at hl
    apply bot_unique
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    change μ (schFace j) ≤ ENNReal.ofReal (‖T (schBasis (e (ψ n)))‖ ^ 2)
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,h,schColumn_sq]
    exact hm _
  have h (j : Fin d) : ∀ᵐ w ∂μ, w ∉ schFace j := by simpa [ae_iff] using he j
  filter_upwards [hμ,ae_all_iff.mpr h] with w hw hh
  exact fun j => lt_of_le_of_ne (hw j) fun he => hh j ⟨hw,he⟩

end
end PolydiscLean
