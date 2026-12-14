import PolydiscLean.StrictTent
open MeasureTheory Filter Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem strictArcWindow_mem {a : Circle1} {s : ℝ} {w : ℂ} (h : w ∈ strictArcWindow a s)
    (hs : s < 1) : 0 < ‖w‖ ∧ ‖w‖ < 1 := by
  obtain ⟨⟨u,r⟩,⟨_,hr⟩,rfl⟩ := h
  change r ∈ Ioo (1-s) 1 at hr
  have h0 := (sub_pos.mpr hs).trans hr.1
  change 0 < ‖(r:ℂ) * boundaryPoint u‖ ∧ ‖(r:ℂ) * boundaryPoint u‖ < 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0,
    show ‖boundaryPoint u‖ = 1 from Circle.norm_coe _,mul_one]
  exact ⟨h0,hr.2⟩

theorem strictTent_interior {V : Set Torus2} {w : Fin 2 → ℂ} (h : w ∈ strictTent V) :
    ∀ j, 0 < ‖w j‖ ∧ ‖w j‖ < 1 := by
  obtain ⟨a,b,s,t,hs,ht,_,hx,hy⟩ := h
  intro j
  fin_cases j
  · exact strictArcWindow_mem hx hs.2
  · exact strictArcWindow_mem hy ht.2

theorem treeRadius_strict {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) {M : ℕ} (hm : 0 < M)
    (a : Circle1) :
    let s := 2 * (1 - treeRadius t M)
    s ∈ Ioo (0:ℝ) 1 ∧ (treeRadius t M : ℂ) * boundaryPoint a ∈ strictArcWindow a s := by
  intro s
  have hh := (treeRadius_range ht hm).2
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h : 1 - treeRadius t M ≤ t := (le_mul_of_one_le_left (sub_nonneg.mpr hh.le) hM).trans
    (treeRadius_depth hm)
  have hs : s ∈ Ioo (0:ℝ) 1 := by unfold s; constructor <;> linarith
  refine ⟨hs,⟨(a,treeRadius t M),⟨Metric.mem_ball_self (half_pos hs.1),?_⟩,rfl⟩⟩
  change treeRadius t M ∈ Ioo (1-s) 1
  unfold s
  exact ⟨by linarith,hh⟩

theorem prop_finite (K : ℕ) :
    ∃ (P : PhaseProfile) (t : ℝ), 0 < t ∧ t < 1/4 ∧ ∀ᶠ B : ℕ in atTop,
      let μ := treeMeasure B K t P.c
      let V := P.omegaSet B K
      let D := P.goodTori B K t
      IsOpen V ∧ haar2.real V ≤ 16 / (K+4 : ℝ) ∧
      IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, ∃ i ∈ Finset.range (2^K), ∃ z : Torus2, w = treeTorus B K t i z ∧ w ∈ polydisc 2) ∧
      IsCompact D ∧ D ⊆ interior (strictTent V) ∧ ENNReal.ofReal (9/10) ≤ μ D ∧
      ∀ f : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ f (polydisc 2) →
        (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ≤ finiteTreeBound * polyHardy 2 f := by
  obtain ⟨P,hk⟩ := PhaseProfile.exists_large K
  obtain ⟨t,ht,ht',hm⟩ := P.window_margin K
  refine ⟨P,t,ht,ht',?_⟩
  filter_upwards [eventually_ge_atTop (2*P.D+2),
    tree_probability_embedding K ht P.c P.dc P.bound] with B hb h
  refine ⟨P.omega_open B K,P.omega_area hb K,h.1,h.2.1,P.goodTori_compact B K t,?_,
    P.goodTori_mass hb hk t,h.2.2⟩
  rw [(strictTent_open _).interior_eq]
  intro w hw
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_iUnion₂.mp hw
  have hx := treeRadius_strict ht ht' (M := freq B K 0 i) (pow_pos (by omega) _) z.1
  have hy := treeRadius_strict ht ht' (M := revFreq B K 0 i) (pow_pos (by omega) _) z.2
  refine ⟨z.1,z.2,_,_,hx.1,hy.1,?_,hx.2,hy.2⟩
  intro u hu
  exact hm B (by omega) i (Finset.mem_range.mp hi) z hz u
    (by simpa only [Metric.mem_ball,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hu.1)
    (by simpa only [Metric.mem_ball,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hu.2)

end
end PolydiscLean
