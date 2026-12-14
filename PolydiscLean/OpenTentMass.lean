import PolydiscLean.OpenSideMass
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem sideProduct_pi (I : Fin d → Set Circle1) : sideProduct I = Set.univ.pi I := by
  ext x
  simp [sideProduct,Set.mem_pi]

theorem openTent_mass {Ω : Set (Torus d)} {w : Fin d → ℂ} (hw : w ∈ polydisc d)
    (h : w ∈ openTent Ω) :
    (1/50:ℝ)^d ≤ ∫ x in Ω, schPoisson w x ∂torusMeasure d := by
  obtain ⟨I,hI,hi⟩ := h
  have hμ : Integrable (schPoisson w) (torusMeasure d) :=
    pack_cont_integrable (schPoisson_continuous hw)
  refine le_trans ?_ (setIntegral_mono_set hμ.integrableOn
    (ae_of_all _ (fun x => (schPoisson_positive hw x).le)) (Filter.Eventually.of_forall hI))
  rw [sideProduct_pi,torusMeasure,Measure.restrict_pi_pi]
  unfold schPoisson
  rw [integral_fintype_prod_eq_prod (fun j x => discPoisson (w j) x)]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun _ _ => by norm_num : ∀ j : Fin d, j ∈ (univ : Finset (Fin d)) → (0:ℝ) ≤ 1/50)
      (fun j _ => openSide_mass (hi j) (hw j))

def packIndicator (Ω : Set (Torus d)) := Ω.indicator (fun _ => (1:ℝ))

theorem openTent_cell {Ω : Set (Torus d)} (hΩ : MeasurableSet Ω) {R : SchIndex d}
    {w : Fin d → ℂ} (hw : w ∈ schCell R) (h : w ∈ openTent Ω) :
    1 ≤ (50*338:ℝ)^d * packAvg (packIndicator Ω) R := by
  have ho : w ∈ polydisc d := by rw [← schCell_partition]; exact mem_iUnion.mpr ⟨R,hw⟩
  have he : packAvg (packIndicator Ω) R = ∫ x in Ω, packP R x ∂torusMeasure d := by
    rw [← integral_indicator hΩ]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ Ω <;> simp [packIndicator,hx])
  have hl : (1/50:ℝ)^d ≤ 338^d * packAvg (packIndicator Ω) R := by
    rw [he,← integral_const_mul]
    refine (openTent_mass ho h).trans (integral_mono
      (pack_cont_integrable (schPoisson_continuous ho)).integrableOn
      ((pack_cont_integrable (packP_cont R)).const_mul _).integrableOn
      (fun x => schPoisson_compare_pi hw x))
  rw [mul_pow,mul_assoc]
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 50^d)
  rwa [← mul_pow,show (50:ℝ)*(1/50) = 1 by norm_num,one_pow] at hh

end
end PolydiscLean

