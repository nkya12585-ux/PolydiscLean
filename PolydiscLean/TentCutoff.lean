import PolydiscLean.AngularMean
import Mathlib.Topology.UrysohnsLemma
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem tent_cutoff {V : Set Torus2} {D : Set (Fin 2 → ℂ)}
    (hd : IsCompact D) (hs : D ⊆ interior (strictTent V)) :
    ∃ χ : C((Fin 2 → ℂ),ℝ), EqOn χ 1 D ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ strictTent V ∧ ∀ x, χ x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨k,hk,hkc,hdk,hkv⟩ := exists_compact_closed_between hd (strictTent_open V)
    (hs.trans interior_subset)
  obtain ⟨χ,hχ,h0,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hd
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hdk)
  refine ⟨χ,hχ,hc,(closure_minimal ?_ hkc).trans hkv,hb⟩
  intro x hx
  by_contra hn
  exact hx (h0 (show x ∉ interior k from fun h => hn (interior_subset h)))

namespace PhaseProfile
variable (P : PhaseProfile)

theorem terminal_cutoff (H : PhaseData) {B K : ℕ} (hb : 1 ≤ B) (t : ℝ)
    (hc : ∀ i z, |P.angularLaw H B K i K z - ‖weight B K i P.c z‖| ≤ 1/100)
    {χ : C((Fin 2 → ℂ),ℝ)} (hχ : ∀ w, χ w ∈ Icc (0:ℝ) 1)
    (hd : EqOn χ 1 (P.goodTori B K t))
    (hm : ENNReal.ofReal (9/10) ≤ treeMeasure B K t P.c (P.goodTori B K t)) :
    (89:ℝ)/100 ≤ P.terminalMean H B K t χ := by
  have h := P.terminalMean_comparison H hb K t hc χ χ.continuous (fun w => (hχ w).1)
    (A := 1) (fun i => by
      refine le_trans (b := ∫ _ : Torus2, (1:ℝ) ∂haar2)
        (integral_mono (compact_integrable (χ.continuous.comp (treeTorus_continuous B K t i)))
          (integrable_const _) (fun z => (hχ _).2)) ?_
      simp)
  have h₁ : ENNReal.ofReal (9/10) ≤ ∫⁻ w, ENNReal.ofReal (χ w) ∂treeMeasure B K t P.c := by
    refine hm.trans ?_
    rw [← lintegral_indicator_one (P.goodTori_compact B K t).measurableSet]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ P.goodTori B K t
    · simp [hw,hd hw]
    · simp [hw]
  rw [treeMeasure_integral _ _ _ _ _ χ.continuous (fun w => (hχ w).1)] at h₁
  have h₂ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ K)
    (Finset.sum_nonneg fun i _ => integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hχ _).1))).mp h₁
  linarith [(abs_le.mp h).1]

end PhaseProfile
end
end PolydiscLean

