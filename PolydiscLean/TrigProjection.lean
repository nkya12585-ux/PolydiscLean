import PolydiscLean.MixMass
open MeasureTheory Set Filter
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

variable {μ : Measure DiscPoint} {p : ℝ} {k : ℕ} {C : ℝ≥0∞}

def projBound (p : ℝ) (k : ℕ) (C : ℝ≥0∞) :=
  (2:ℝ≥0∞)^p * (C * ENNReal.ofReal (mixCost k))

theorem projBound_finite (hp : 2 ≤ p) (k) (hC : C ≠ ∞) : projBound p k C ≠ ∞ := by
  unfold projBound
  have hp' : 0 ≤ p := by linarith
  finiteness

theorem projBound_sub (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2) (hp : 2 ≤ p)
    {f g : Torus2 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf' : trigOutput μ p f ≤ C * ENNReal.ofReal (mixMass k f))
    (hg' : trigOutput μ p g ≤ C * ENNReal.ofReal (mixMass k g))
    (he : ∀ i, evenMass i f + evenMass i g ≤ 2*evenCost i * evenMass i (fun x => f x-g x)) :
    trigOutput μ p (fun x => f x - g x) ≤
      projBound p k C * ENNReal.ofReal (mixMass k (fun x => f x-g x)) := by
  refine (trigOutput_sub hs (by linarith) hf hg).trans ?_
  have ht := add_le_add hf' hg'
  rw [← mul_add,← ENNReal.ofReal_add (mixMass_nonneg _ _) (mixMass_nonneg _ _)] at ht
  unfold projBound
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul' le_rfl (ht.trans (mul_le_mul' le_rfl ?_))
  rw [← ENNReal.ofReal_mul (by unfold mixCost; linarith [evenCost_pos 0,evenCost_pos k])]
  exact ENNReal.ofReal_le_ofReal (mixSplit k he)

theorem OrientedBound.halfPlane (h : OrientedBound μ p C) (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    (hp : 2 ≤ p) (hk : p ≤ (↑(2*(k+1) : ℕ) : ℝ)) {d : Bool} {f : Torus2 → ℂ}
    (hf : TrigBand (fun a _ => oriented d a) f) :
    trigOutput μ p f ≤ projBound p k C * ENNReal.ofReal (mixMass k f) := by
  obtain ⟨g,u,hg,hu,rfl,he⟩ := hf.split_bound (fun _ b => b)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl
  have hu' : TrigBand (fun a b => oriented (!d) a ∧ 0 ≤ b) (fun x => conj (u x)) := by
    refine hu.star fun a b hab => ?_
    cases d <;> simp [oriented] at hab ⊢ <;> constructor <;> omega
  exact projBound_sub hs hp hg.cont hu.cont
    ((h.quadrant hs (by linarith) hg).trans (mul_le_mul' le_rfl (trigInput_mix hp hk hg.cont)))
    ((h.opposite hs (by linarith) hu').trans (mul_le_mul' le_rfl (trigInput_mix hp hk hu.cont))) he

theorem OrientedBound.full (h : OrientedBound μ p C) (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    (hp : 2 ≤ p) (hk : p ≤ (↑(2*(k+1) : ℕ) : ℝ)) {f : Torus2 → ℂ}
    (hf : TrigBand (fun _ _ => True) f) :
    trigOutput μ p f ≤ projBound p k (projBound p k C) * ENNReal.ofReal (mixMass k f) := by
  obtain ⟨g,u,hg,hu,rfl,he⟩ := hf.split_bound (fun a _ => a)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl
  exact projBound_sub hs hp hg.cont hu.cont
    (h.halfPlane hs hp hk (d := false) (hg.mono fun _ _ h => h.2))
    (h.halfPlane hs hp hk (d := true) (hu.mono fun _ _ h => h.2.le)) he

end
end PolydiscLean
