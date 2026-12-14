import PolydiscLean.InteriorTrace
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def AnalyticEmbeddingCompact (μ : Measure DiscPoint) :=
  ∀ f : ℕ → DiscPoint → ℂ, (∀ n, AnalyticOnNhd ℂ (f n) (polydisc 2)) →
    (∀ n, polyHardy 2 (f n) ≤ 1) →
    ∃ (h : ∀ n, MemLp (f n) 2 μ) (ψ : ℕ → ℕ) (g : Lp ℂ 2 μ), StrictMono ψ ∧
      Tendsto (fun n => (h (ψ n)).toLp (f (ψ n))) atTop (𝓝 g)

theorem InteriorTrace.dist_le {Φ : DiscPoint → DiscPoint} {W : Torus 2 → DiscPoint}
    (H : InteriorTrace Φ W) {f g : DiscPoint → ℂ}
    (hf : ContinuousOn f (polydisc 2)) (hg : ContinuousOn g (polydisc 2))
    (hm : MemLp f 2 ((torusMeasure 2).map W)) (hn : MemLp g 2 ((torusMeasure 2).map W)) :
    edist (hm.toLp f) (hn.toLp g) ≤
      polyHardy 2 (fun z => f (Φ z) - g (Φ z)) ^ (1/2:ℝ) := by
  rw [Lp.edist_toLp_toLp,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (hm.sub hn).aestronglyMeasurable,eLpNorm'_eq_lintegral_eNorm,ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (H.fatou (hf.sub hg)) (by norm_num)

theorem InteriorTrace.compact {Φ : DiscPoint → DiscPoint} {W : Torus 2 → DiscPoint}
    (H : InteriorTrace Φ W) (hc : AnalyticHardyCompact 2 2 2 Φ) :
    AnalyticEmbeddingCompact ((torusMeasure 2).map W) := by
  intro f hf hu
  let h := fun n => H.memLp hc (hf n) (hu n)
  obtain ⟨ψ,g,hψ,hg,_,ht⟩ := hc f hf hu
  let e := fun n => polyHardy 2 (fun z => f (ψ n) (Φ z) - g z)
  have he : Tendsto e atTop (𝓝 0) := ht
  let D := fun x : ℝ≥0∞ => ((2:ℝ≥0∞)^(2:ℝ) * (x+x)) ^ (1/2:ℝ)
  have hd : Tendsto (fun n => D (e n)) atTop (𝓝 0) := by
    have hh := (ENNReal.continuous_const_mul (a := (2:ℝ≥0∞)^(2:ℝ)) (by finiteness)).continuousAt
      (x := (0:ℝ≥0∞)+0) |>.tendsto.comp (he.add he)
    simpa [D,Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)]
      using hh.ennrpow_const (1/2:ℝ)
  let L := fun n => (h (ψ n)).toLp (f (ψ n))
  suffices hL : CauchySeq L by
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hL
    exact ⟨h,ψ,v,hψ,hv⟩
  have hle (i j) : edist (L i) (L j) ≤
      ((2:ℝ≥0∞)^(2:ℝ) * (e i + e j)) ^ (1/2:ℝ) := by
    refine (H.dist_le (hf _).continuousOn (hf _).continuousOn (h _) (h _)).trans
      (ENNReal.rpow_le_rpow ?_ (by norm_num))
    have hcont : ContinuousOn (fun z => f (ψ i) (Φ z) - g z) (polydisc 2) :=
      ((hf _).continuousOn.comp H.diff.continuousOn H.maps).sub hg.continuousOn
    simpa only [sub_sub_sub_cancel_right] using polyHardy_sub_le (by norm_num : (0:ℝ)<2)
      (g := fun z => f (ψ j) (Φ z) - g z) hcont
  refine EMetric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (Iio_mem_nhds hε))
  refine ⟨N,fun i hi j hj => ?_⟩
  rcases le_total (e i) (e j) with hij|hji
  · exact (hle i j).trans_lt (lt_of_le_of_lt
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add hij le_rfl)) (by norm_num)) (hN j hj))
  · exact (hle i j).trans_lt (lt_of_le_of_lt
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (add_le_add le_rfl hji)) (by norm_num)) (hN i hi))

end
end PolydiscLean
