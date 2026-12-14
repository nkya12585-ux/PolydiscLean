import PolydiscLean.DiscMixLimit
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def discVectors {ι : Type} (R : ℝ) (a : DiscPoint) (F : ι → DiscPoint → ℝ) :=
  (fun p i => discMean (F i) p) '' {p | DiscTrial R a p}

set_option maxHeartbeats 600000 in
theorem discMix_closure {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
    (hf : ∀ i, Continuous (F i)) {R : ℝ} {a : DiscPoint} {p q : ℂ → DiscPoint}
    (hp : DiscTrial R a p) (hq : DiscTrial R a q) (t : ℝ) (n : ℕ) :
    (fun i => discDoubleMean (F i) (discMix p q t n)) ∈ closure (discVectors R a F) := by
  let f : Fin 2 → ℂ → DiscPoint := ![p,q]
  let g : Fin 2 → Circle1 → ℂ :=
    ![fun x => (discMixWeight t n x : ℂ),fun x => ((1-discMixWeight t n x : ℝ) : ℂ)]
  have hg : ∀ i, Continuous (g i) := by
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal.comp (discMixWeight_cont t n)
    · exact Complex.continuous_ofReal.comp (continuous_const.sub (discMixWeight_cont t n))
  have h : ∀ i, DiscPoly (f i) := by
    intro i
    fin_cases i
    · exact hp.1
    · exact hq.1
  have he : discPatch ((fun _ : ℂ => a) ∘ boundaryPoint) g f = discMix p q t n := by
    funext z
    simp only [discPatch,Function.comp_apply,Fin.sum_univ_two,g,f,Matrix.cons_val_zero,
      Matrix.cons_val_one,hp.2.1,hq.2.1,Complex.coe_smul,smul_sub,sub_smul,one_smul,discMix]
    abel
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v,hv,h0,hb,hh⟩ := discSample hf (discMix_cont hp.1 hq.1 t n) (discMix_lt hp hq t n)
    (a := a) (fun δ hd => by
      rw [← he]
      exact discPatch_approx (discPoly_const a) hg h hd) hε
  refine ⟨_,⟨v,⟨hv,h0,hb⟩,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (pi_norm_lt_iff hε).mpr fun i => by simpa only [Pi.sub_apply,dist_eq_norm] using hh i

end
end PolydiscLean
