import PolydiscLean.LemmaInsert
import PolydiscLean.TreeRectangle
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem prop_disc_eventually (K : ℕ) :
    ∃ (P : PhaseProfile) (t : ℝ) (H : PhaseData), ∀ᶠ B : ℕ in atTop,
      ∃ D : DiscProcess K, D.P = P ∧ D.t = t ∧ D.H = H ∧ D.B = B ∧
      (∀ a b x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        treeMeasure B K t P.c (bidiscBox 0 a x b y) ≤ ENNReal.ofReal (2*x*y)) ∧
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ a : DiscPoint, (∀ j, ‖a j‖ ≤ 1/4) →
      ∃ p, DiscTrial R a p ∧ (∀ z, ‖z‖ ≤ 1 → ‖p z‖ < R) ∧ 1/6 ≤ discMean D.χ p ∧
        (∀ Q, DiscUnit Q → discMean (discSq Q) p ≤ discBound) ∧
        ∀ f : DiscPoint → ℂ, AnalyticOnNhd ℂ f (polydisc 2) →
          (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂haar1.map (p ∘ boundaryPoint)) ≤
            ENNReal.ofReal discBound * polyHardy 2 f := by
  obtain ⟨P,t,ht,ht',hf⟩ := prop_finite K
  obtain ⟨H,h⟩ := P.eq_close K
  obtain ⟨L,hL⟩ := tree_cutoff_exists ht K
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(t/2))
  refine ⟨P,t,H,?_⟩
  filter_upwards [eventually_ge_atTop (2*P.D+2),eventually_gt_atTop (4*L),
    h,H.radius_lower K ht ht',hf,eventually_ge_atTop n] with B hb hb' hc hlo hs hn'
  obtain ⟨_,harea,_,_,hd,hv,hm,_⟩ := hs
  obtain ⟨χ,hχ,hcmp,hsupp,hcut⟩ := tent_cutoff hd hv
  have hb1 : 1 ≤ B := by omega
  let D : DiscProcess K := ⟨P,H,B,t,χ,hb1,ht,hlo,harea,hcmp,hsupp,hcut,
    P.terminal_cutoff H hb1 t hc hcut hχ hm,P.terminal_embedding H hb hb' ht hL hc⟩
  have htB := (div_lt_iff₀ (by positivity : 0 < t/2)).mp (hn.trans_le (Nat.cast_le.mpr hn'))
  rw [mul_comm] at htB
  exact ⟨D,rfl,rfl,rfl,rfl,tree_rectangle P hb K ht (by linarith) htB,prop_disc D⟩

theorem closed_strip {a x : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hn : (0 : Circle1) ∉ expandedArc a x 1) :
    PairStrip (expandedArc a x 1 ×ˢ univ) := by
  have hr : haar2.real (expandedArc a x 1 ×ˢ (univ : Set Circle1)) = x := by
    simpa [measureReal_def,haar2,Measure.prod_prod] using arc_length a hx.le hx'
  refine ⟨(measurable_expandedArc _ _ _).prod MeasurableSet.univ,by rwa [hr],?_,
    fun _ h => hn h.1⟩
  have hi : circleArc a x ×ˢ (univ : Set Circle1) ⊆ interior (expandedArc a x 1 ×ˢ univ) := by
    refine interior_maximal (Set.prod_mono (circleArc_subset_expandedArc a x hx') (Subset.refl _)) ?_
    rw [circleArc_ball a hx']
    exact isOpen_ball.prod isOpen_univ
  have hl := measureReal_mono (μ := haar2) hi
  rw [measureReal_sdiff interior_subset isOpen_interior.measurableSet,hr]
  have hc : haar2.real (circleArc a x ×ˢ (univ : Set Circle1)) = x := by
    simp [measureReal_def,haar2,Measure.prod_prod,circleArc_mass a hx',ENNReal.toReal_ofReal hx.le]
  rw [hc] at hl
  exact sub_eq_zero.mpr (le_antisymm hl ((measureReal_mono interior_subset).trans_eq hr))

end
end PolydiscLean
