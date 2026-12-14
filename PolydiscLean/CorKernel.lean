import PolydiscLean.BidiscEssential
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem kernel_measure_comparison :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ), IsFiniteMeasure μ →
    (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) →
    let A := ⨆ R, dyadicRatio μ R
    A ≤ K * kernelSup μ 1 ∧ kernelSup μ 1 ≤ L * A ∧
    dyadicTail μ ≤ K * kernelTail μ ∧ kernelTail μ ≤ L * dyadicTail μ := by
  let K := (ENNReal.ofReal kernelFloor ^ 2)⁻¹
  let B := (∑' k, kernelWeight k)^2
  have hK : K ≠ ∞ := ENNReal.inv_ne_top.mpr
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr kernelFloor_pos).ne')
  have hB : B ≠ ∞ := ENNReal.pow_ne_top kernelWeight_finite
  refine ⟨K,B*4*36,hK,by finiteness,?_⟩
  intro μ hf hμ A
  obtain ⟨h₁,h₂⟩ := dyadic_bounded_comparison μ
  obtain ⟨h₃,h₄,_,_⟩ := rectangleTail_bounds μ
  refine ⟨h₁.trans (rectangle_le_kernelSup μ 1),?_,h₃.trans (rectangleTail_le_kernelTail μ),?_⟩
  · have h : kernelSup μ 1 ≤ B * rectanglePower μ 1 :=
      iSup_le fun b => iSup_le fun hb => iSup_le fun _ => kernelTest_le_rectangle μ hμ hb
    refine h.trans ((mul_le_mul' le_rfl h₂).trans ?_)
    rw [← mul_assoc]
    have hB4 : B ≤ B*4 := by simpa using mul_le_mul' (le_refl B) (by norm_num : (1:ℝ≥0∞) ≤ 4)
    exact mul_le_mul' (mul_le_mul' hB4 le_rfl) le_rfl
  · rw [mul_assoc,mul_assoc]
    exact (kernelTail_le_rectangleTail μ hμ).trans
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl h₄))

theorem kernelTail_zero_iff (μ : Measure (Fin 2 → ℂ)) :
    kernelTail μ = 0 ↔
      Tendsto (fun b : polydisc 2 => kernelTest μ b.val)
        (comap (fun b : polydisc 2 => ‖b.val‖) (𝓝[<] 1)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨s,hs⟩ := iInf_lt_iff.mp (show kernelTail μ < ε by rwa [h])
    have he : ∀ᶠ x in (𝓝[<] (1:ℝ)), 1 - s.val < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self _ s.property))
    filter_upwards [tendsto_comap.eventually he] with b hb
    exact (show kernelTest μ b.val ≤ kernelSup μ s.val from
      le_iSup_of_le b.val (le_iSup_of_le b.property (le_iSup_of_le hb.le le_rfl))).trans hs.le
  · intro h
    by_contra! hn
    obtain ⟨ε,hε,he⟩ := exists_between (pos_iff_ne_zero.mpr hn)
    obtain ⟨S,hS,hsub⟩ := mem_comap.mp (h ε hε)
    obtain ⟨δ,hδ,hinc⟩ := Metric.mem_nhdsWithin_iff.mp hS
    apply he.not_ge
    refine (iInf_le (fun s : Ioi (0:ℝ) => kernelSup μ s.val)
      ⟨δ/2,half_pos hδ⟩).trans ?_
    refine iSup_le fun b => iSup_le fun hb => iSup_le fun hs => ?_
    have hb' : ‖b‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hb
    have hd : dist ‖b‖ 1 < δ := by
      change 1 - δ/2 ≤ ‖b‖ at hs
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact @hsub ⟨b,hb⟩ (hinc ⟨hd,hb'⟩)

theorem cor_kernel {p : ℝ} (hp : 2 ≤ p) :
    ∃ K L U V : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ U ≠ ∞ ∧ V ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin 2 → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc 2) →
    ∀ {W : Torus m → Fin 2 → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    let B := kernelSup μ 1
    analyticCompPower p Φ ≤ K * B ∧ B ≤ L * analyticCompPower p Φ ∧
    ((analyticCompBounds p Φ).Nonempty ↔ B ≠ ∞) ∧
    (AnalyticHardyCompact m 2 p Φ ↔ Tendsto (fun b : polydisc 2 => kernelTest μ b.val)
        (comap (fun b : polydisc 2 => ‖b.val‖) (𝓝[<] 1)) (𝓝 0)) ∧
    ((analyticCompBounds p Φ).Nonempty →
      analyticHardyEssentialPower p Φ ≤ U * kernelTail μ ∧
      kernelTail μ ≤ V * analyticHardyEssentialPower p Φ) := by
  obtain ⟨K,L,hK,hL,H⟩ := dyadic_operator_bounds hp
  obtain ⟨U,V,hU,hV,HE⟩ := eq_essential hp
  obtain ⟨A,B,hA,hB,HB⟩ := kernel_measure_comparison
  refine ⟨K*A,B*L,U*A,B*V,by finiteness,by finiteness,by finiteness,by finiteness,?_⟩
  intro m Φ hd hΦ W σ hσ ht μ T
  obtain ⟨hprob,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hf : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H hd hΦ hσ ht
  obtain ⟨ha,hb,hc,he⟩ := HB μ hf hμ
  refine ⟨h₁.trans ((mul_le_mul' le_rfl ha).trans_eq (mul_assoc _ _ _).symm),
    hb.trans ((mul_le_mul' le_rfl h₂).trans_eq (mul_assoc _ _ _).symm),h₃.trans ?_,h₄.trans ?_,?_⟩
  · exact ⟨fun h => ne_top_of_le_ne_top (ENNReal.mul_ne_top hB h) hb,
      fun h => ne_top_of_le_ne_top (ENNReal.mul_ne_top hA h) ha⟩
  · rw [← kernelTail_zero_iff,← dyadicTail_zero_iff]
    exact ⟨fun h => le_antisymm (he.trans (by rw [h,mul_zero])) zero_le,
      fun h => le_antisymm (hc.trans (by rw [h,mul_zero])) zero_le⟩
  · intro h
    obtain ⟨hx,hy,_⟩ := HE hd hΦ hσ ht h
    rw [dyadicC0Distance_eq] at hx hy
    exact ⟨hx.trans ((mul_le_mul' le_rfl hc).trans_eq (mul_assoc _ _ _).symm),
      he.trans ((mul_le_mul' le_rfl hy).trans_eq (mul_assoc _ _ _).symm)⟩

end
end PolydiscLean
