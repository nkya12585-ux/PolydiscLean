import PolydiscLean.RectanglePeak
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def bidiscBox (j : Fin 2) (a t b u : ℝ) : Set (Fin 2 → ℂ) :=
  {w | w j ∈ discWindow a t ∧ w (j.succAbove 0) ∈ discWindow b u}

def rectanglePower (μ : Measure (Fin 2 → ℂ)) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (j : Fin 2) (a : ℝ) (t : ℝ) (b : ℝ) (u : ℝ) (_ : 0 < t ∧ t ≤ s ∧ t ≤ 1) (_ : 0 < u ∧ u ≤ 1),
    μ (bidiscBox j a t b u) / (ENNReal.ofReal t * ENNReal.ofReal u)

theorem rectanglePower_mono (μ : Measure (Fin 2 → ℂ)) : Monotone (rectanglePower μ) := by
  intro s s' h
  unfold rectanglePower
  refine iSup_mono fun j => iSup_mono fun a => iSup_mono fun t => iSup_mono fun b =>
    iSup_mono fun u => iSup_le fun ht => ?_
  exact le_iSup_of_le ⟨ht.1,ht.2.1.trans h,ht.2.2⟩ le_rfl

theorem discWindow_measurable (a t : ℝ) : MeasurableSet (discWindow a t) := by
  have h : IsCompact (expandedArc a t 1) :=
    isCompact_Icc.image (AddCircle.continuous_mk' _)
  exact ((h.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_boundaryPoint.comp continuous_fst))).measurableSet

theorem bidiscBox_measurable (j : Fin 2) (a t b u : ℝ) :
    MeasurableSet (bidiscBox j a t b u) :=
  ((discWindow_measurable a t).preimage (measurable_pi_apply j)).inter
    ((discWindow_measurable b u).preimage (measurable_pi_apply (j.succAbove 0)))

theorem closed_arcFamilyPower_one {d : ℕ} {p : ℝ} (hp : 0 < p) (a t : ℝ) (ht : t ≤ 1)
    (Q : MvPolynomial (Fin d) ℂ) :
    arcFamilyPower ((torusMeasure d).map boundaryValues) p
        (fun _ : Fin 1 => expandedArc a t 1) (fun _ w => MvPolynomial.eval w Q) ≤
      ENNReal.ofReal t * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  refine le_trans (le_of_eq ?_) (arcFamilyPower_one_polynomial hp a t ht Q)
  refine lintegral_congr fun y => lintegral_congr_ae ?_
  have hn (b : ℝ) : ∀ᵐ x ∂haar1, x ≠ (b : Circle1) := by simp [ae_iff, measure_singleton]
  filter_upwards [hn (a-t/2), hn (a+t/2)] with x hl hr
  have he : x ∈ expandedArc a t 1 ↔ x ∈ circleArc a t := by
    refine ⟨fun hx => ?_,fun h => circleArc_subset_expandedArc a t ht h⟩
    simp only [expandedArc, one_mul, min_eq_left ht] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y, ⟨hy.1.lt_of_ne (fun e => hl (by rw [e])),
      hy.2.lt_of_ne (fun e => hr (by rw [e]))⟩, rfl⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  by_cases h : x ∈ circleArc a t
  · rw [indicator_of_mem h, indicator_of_mem (he.mpr h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt he.mp h)]

set_option maxHeartbeats 700000 in
theorem rectanglePower_le_window {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) → ∀ s : ℝ,
      rectanglePower μ s ≤ C * oneCoordinateTestPowerConstantTotal μ p s := by
  obtain ⟨c,K,hc,hcf,hK,H⟩ := rectangle_peak_input hp
  have hk : K + 1 ≠ ∞ := by finiteness
  refine ⟨c⁻¹ * (K+1), ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc.ne') hk,?_⟩
  intro μ hμ s
  unfold rectanglePower
  refine iSup_le fun j => iSup_le fun a => iSup_le fun t => iSup_le fun b =>
    iSup_le fun u => iSup_le fun ht => iSup_le fun hu => ?_
  obtain ⟨Q,hq,hb⟩ := H b u hu.1 hu.2
  let V := ENNReal.ofReal t * ENNReal.ofReal u
  have hv : V ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr ht.1).ne' (ENNReal.ofReal_pos.mpr hu.1).ne'
  have hvf : V ≠ ∞ := by unfold V; finiteness
  have hk0 : (K+1)*V ≠ 0 := mul_ne_zero (by positivity) hv
  have hbound : c * μ (bidiscBox j a t b u) ≤
      oneCoordinateTestPowerConstant μ p s j * ((K+1)*V) := by
    unfold oneCoordinateTestPowerConstant
    rw [ENNReal.iInf_mul_of_ne hk0 (ENNReal.mul_ne_top hk hvf)]
    refine le_iInf fun M => ?_
    have h := M.property 1 (fun _ => a) (fun _ => t)
      (fun _ w => MvPolynomial.eval w Q) (fun _ => ht) (fun _ => ⟨Q,rfl⟩)
    refine le_trans ?_ (h.trans (mul_le_mul' le_rfl
      ((closed_arcFamilyPower_one hp a t ht.2.2 Q).trans
        ((mul_le_mul' le_rfl (hb.trans (mul_le_mul' (show K ≤ K+1 from le_self_add) le_rfl))).trans_eq ?_))))
    · unfold testPower
      rw [← Measure.restrict_apply_univ (μ := μ) (s := bidiscBox j a t b u), ← lintegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral (bidiscBox j a t b u) _)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (bidiscBox_measurable j a t b u), ae_restrict_of_ae hμ]
        with w hw hw'
      rw [Fin.sum_univ_one, indicator_of_mem (show w ∈ (fun x : Fin 2 → ℂ => x j) ⁻¹'
        discWindow a t from hw.1), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]
      exact hq (j.removeNth w) hw.2 (hw' _)
    · unfold V
      ac_rfl
  apply (ENNReal.div_le_iff hv hvf).mpr
  refine le_trans (b := c⁻¹ * (c * μ (bidiscBox j a t b u))) ?_ ?_
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hcf, one_mul]
  · refine (mul_le_mul' le_rfl (hbound.trans (mul_le_mul'
      (le_iSup (oneCoordinateTestPowerConstant μ p s) j) le_rfl))).trans_eq ?_
    unfold oneCoordinateTestPowerConstantTotal V
    ac_rfl

end
end PolydiscLean

