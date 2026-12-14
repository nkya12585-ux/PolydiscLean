import PolydiscLean.DiscCompactCover
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

def DiscTrial (R : ℝ) (a : DiscPoint) (p : ℂ → DiscPoint) :=
  DiscPoly p ∧ p 0 = a ∧ ∀ x, ‖p (boundaryPoint x)‖ < R

def discValues (R : ℝ) (F : DiscPoint → ℝ) (a : DiscPoint) :=
  discMean F '' {p | DiscTrial R a p}

def discEnv (R : ℝ) (F : DiscPoint → ℝ) (a : DiscPoint) :=
  sInf (discValues R F a)

variable {R : ℝ} {F : DiscPoint → ℝ} {a : DiscPoint}

theorem discValues_self (ha : ‖a‖ < R) : F a ∈ discValues R F a := by
  exact ⟨fun _ => a,⟨discPoly_const a,rfl,fun _ => ha⟩,by simp [discMean]⟩

theorem discValues_bdd (hF : Continuous F) (R : ℝ) (a : DiscPoint) :
    BddBelow (discValues R F a) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : DiscPoint) R).image hF).bddBelow
  refine ⟨C,?_⟩
  rintro _ ⟨p,⟨hp,_,hb⟩,rfl⟩
  have hi : Integrable (fun x => F (p (boundaryPoint x))) haar1 :=
    compact_integrable (hF.comp (hp.diff.continuous.comp continuous_boundaryPoint))
  refine le_trans (b := ∫ _ : Circle1, C ∂haar1) (by simp) ?_
  exact integral_mono (integrable_const _) hi fun x =>
    hC ⟨_,mem_closedBall_zero_iff.mpr (hb x).le,rfl⟩

theorem discEnv_le (hF : Continuous F) {p : ℂ → DiscPoint} (hp : DiscTrial R a p) :
    discEnv R F a ≤ discMean F p :=
  csInf_le (discValues_bdd hF R a) ⟨p,hp,rfl⟩

theorem discEnv_trial (ha : ‖a‖ < R) (F : DiscPoint → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p, DiscTrial R a p ∧ discMean F p < discEnv R F a + ε := by
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (show (discValues R F a).Nonempty from ⟨_,discValues_self ha⟩)
    (show discEnv R F a < discEnv R F a + ε from lt_add_of_pos_right _ he)
  exact ⟨p,hp,h⟩

end
end PolydiscLean
