import PolydiscLean.DiscNet
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def discBound := 4*(2*(fourierConstant+1)+1/100) + 2

theorem discBound_pos : 0 < discBound := by
  unfold discBound fourierConstant
  positivity

theorem DiscProcess.unit_disc {K : ℕ} (D : DiscProcess K) {ρ R : ℝ} (hr : D.RadiusBound ρ)
    (hr' : ρ < R) (hr1 : R < 1) {a : DiscPoint} (ha : ∀ j, ‖a j‖ ≤ 1/4) :
    ∃ p, DiscTrial R a p ∧ 1/6 ≤ discMean D.χ p ∧
      ∀ Q, DiscUnit Q → discMean (discSq Q) p ≤ discBound := by
  classical
  have hlo := (D.lower 0 K).trans_le (hr 0 (by positivity) K le_rfl)
  obtain ⟨s,hs,hn⟩ := discNet (by linarith : 0 < R) hr1 (by norm_num : (0:ℝ) < 1)
  let F : Option s → DiscPoint → ℝ
    | none => D.χ
    | some Q => discSq Q.val
  have hf : ∀ i, Continuous (F i) := by
    rintro (_|Q)
    · exact D.χ.continuous
    · exact discSq_cont _
  obtain ⟨_,⟨p,hp,rfl⟩,hh⟩ := Metric.mem_closure_iff.mp (D.mean_closure ha hf hr hr')
    _ (by norm_num : (0:ℝ) < 1/100)
  change DiscTrial R a p at hp
  have h (i) : |D.mean a (F i) - discMean (F i) p| < 1/100 := by
    rw [dist_eq_norm] at hh
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/100)).mp hh i
  refine ⟨p,hp,?_,?_⟩
  · have hh' : |D.mean a D.χ - discMean D.χ p| < 1/100 := h none
    linarith [(abs_lt.mp hh').2,D.mean_cutoff ha]
  · intro Q hQ
    obtain ⟨P,hP,hb⟩ := hn Q hQ
    have ht : |D.mean a (discSq P) - discMean (discSq P) p| < 1/100 := h (some ⟨P,hP⟩)
    have hi : D.mean a (discSq P) ≤ 4*(2*(fourierConstant+1)+1/100) := by
      refine (D.mean_embedding ha P).trans (mul_le_of_le_one_right ?_ ?_)
      · unfold fourierConstant; positivity
      · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hs P hP)
    have hc (T) : Integrable (fun x => discSq T (p (boundaryPoint x))) haar1 :=
      compact_integrable ((discSq_cont T).comp (hp.1.diff.continuous.comp continuous_boundaryPoint))
    have hu : discMean (discSq Q) p ≤ discMean (discSq P) p + 1 := by
      unfold discMean
      have hh' := integral_mono (hc Q) ((hc P).add (integrable_const (1:ℝ))) (fun x => by
        have hx := hb _ (hp.2.2 x).le
        rw [Real.dist_eq,abs_lt] at hx
        simp only [Pi.add_apply]
        linarith)
      rw [integral_add' (hc P) (integrable_const (1:ℝ))] at hh'
      simpa using hh'
    unfold discBound
    linarith [(abs_lt.mp ht).1]

end
end PolydiscLean
