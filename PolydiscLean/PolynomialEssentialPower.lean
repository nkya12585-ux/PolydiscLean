import PolydiscLean.TheoremTailLower
import PolydiscLean.TheoremTailUpper

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

def polynomialDilationAction {m d : ℕ} (Φ : (Fin m → ℂ) → Fin d → ℂ) (r : ℝ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] ((Fin m → ℂ) → ℂ) where
  toFun Q z := MvPolynomial.eval ((r : ℂ) • Φ z) Q
  map_add' P Q := by
    ext z
    exact map_add _ _ _
  map_smul' c Q := by
    ext z
    change MvPolynomial.eval ((r : ℂ) • Φ z) (c • Q) =
      c * MvPolynomial.eval ((r : ℂ) • Φ z) Q
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

theorem polynomialDilationAction_eval {m d : ℕ} (Φ : (Fin m → ℂ) → Fin d → ℂ) (r : ℝ)
    (Q : MvPolynomial (Fin d) ℂ) (z : Fin m → ℂ) :
    polynomialDilationAction Φ r Q z = MvPolynomial.eval (Φ z) (dilateMvPolynomial r Q) :=
  (eval_dilateMvPolynomial r Q (Φ z)).symm

theorem polynomialDilationAction_differentiable {m d : ℕ}
    {Φ : (Fin m → ℂ) → Fin d → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (r : ℝ) (Q : MvPolynomial (Fin d) ℂ) :
    DifferentiableOn ℂ (polynomialDilationAction Φ r Q) (polydisc m) := by
  rw [show (polynomialDilationAction Φ r Q : (Fin m → ℂ) → ℂ) =
    (fun z => MvPolynomial.eval (Φ z) (dilateMvPolynomial r Q)) from funext (polynomialDilationAction_eval Φ r Q)]
  exact (differentiable_mvPolynomial_eval _).comp_differentiableOn hd

set_option maxHeartbeats 700000 in
theorem polynomialDilationAction_compact {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q))
    (r : Radius) : PolynomialActionCompact m d p (polynomialDilationAction Φ r.val) := by
  intro Q hQ
  obtain ⟨ψ, g, hψ, _, ht⟩ :=
    polyHardy_arzela_dilation hp r.property.1.le r.property.2 Q ENNReal.one_ne_top hQ
  let F := fun n => polynomialDilationAction Φ r.val (Q (ψ n))
  have hfd (n) : DifferentiableOn ℂ (F n) (polydisc m) :=
    polynomialDilationAction_differentiable hd r.val _
  have hfin (n) : polyHardy p (F n) ≠ ∞ := by
    let S := dilateMvPolynomial r.val (Q (ψ n))
    let G : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w (Q (ψ n))
    have hE : (fun w => MvPolynomial.eval w S) = fun w => G ((r.val : ℂ) • w) :=
      funext (eval_dilateMvPolynomial r.val (Q (ψ n)))
    have hD : polyHardy p (fun w => MvPolynomial.eval w S) ≤ 1 := by
      rw [hE]
      exact (polyHardy_dilation_le (p := p) r.property.1 r.property.2.le G).trans (hQ (ψ n))
    have hFy : F n = fun z => MvPolynomial.eval (Φ z) S :=
      funext (polynomialDilationAction_eval Φ r.val (Q (ψ n)))
    rw [hFy]
    have hB : C * polyHardy p (fun w => MvPolynomial.eval w S) ≤ C :=
      (mul_le_mul' (le_refl C) hD).trans_eq (mul_one C)
    exact ne_top_of_le_ne_top hC ((hpoly S).trans hB)
  have hcauchy : ∀ δ : ℝ≥0∞, 0 < δ → ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      polyHardy p (fun z => F a z - F b z) ≤ δ := by
    intro δ hδ
    by_cases hδtop : δ = ∞
    · exact ⟨0, fun a b _ _ => hδtop ▸ le_top⟩
    let ε := δ.toReal ^ (1 / p)
    have hε : 0 < ε := Real.rpow_pos_of_pos (ENNReal.toReal_pos hδ.ne' hδtop) _
    have hεpow : ENNReal.ofReal ε ^ p = δ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hε.le hp.le]
      unfold ε
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, div_mul_cancel₀ _ hp.ne', Real.rpow_one,
        ENNReal.ofReal_toReal hδtop]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε))
    refine ⟨N, fun a b ha hb => ?_⟩
    rw [← hεpow]
    apply polyHardy_const_le hp hε.le
    intro z hz
    have hw : Φ z ∈ closedPolydisc d := fun j => (hΦ hz j).le
    have ha' : dist (g (Φ z)) (F a z) < ε / 2 := hN a ha _ hw
    have hb' : dist (g (Φ z)) (F b z) < ε / 2 := hN b hb _ hw
    have hdist := (dist_triangle (F a z) (g (Φ z)) (F b z)).trans_lt
      ((add_lt_add (by rwa [dist_comm]) hb').trans_eq (by ring))
    simpa only [dist_eq_norm] using hdist.le
  obtain ⟨G, hdG, hfinG, hG⟩ := polyHardy_complete hp F hfd hfin hcauchy
  exact ⟨ψ, G, hψ, hdG, hfinG, hG⟩

def polynomialEssentialPower {m d : ℕ} (p : ℝ) (Φ : (Fin m → ℂ) → Fin d → ℂ) : ℝ≥0∞ :=
  ⨅ K : {K : MvPolynomial (Fin d) ℂ →ₗ[ℂ] ((Fin m → ℂ) → ℂ) //
      PolynomialActionCompact m d p K ∧ ∀ Q, DifferentiableOn ℂ (K Q) (polydisc m)},
    ⨆ Q : {Q : MvPolynomial (Fin d) ℂ // polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1},
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q.val - K.val Q.val z)

set_option maxHeartbeats 700000 in
theorem polynomialEssentialPower_le_collar {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q)) :
    polynomialEssentialPower p Φ ≤ (2 : ℝ≥0∞) ^ p * 2 *
      ⨅ n, polynomialCollarPower ((torusMeasure m).map W) p (radii n).val := by
  let μ := (torusMeasure m).map W
  obtain ⟨hprob, _, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  let hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  have he (r : Radius) (Q : MvPolynomial (Fin d) ℂ) :
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - polynomialDilationAction Φ r.val Q z) =
        ∫⁻ w, ‖MvPolynomial.eval w Q - MvPolynomial.eval ((r.val : ℂ) • w) Q‖ₑ ^ p ∂μ := by
    let f : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w (Q - dilateMvPolynomial r.val Q)
    have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval _
    simpa only [Function.comp_def, f, map_sub, polynomialDilationAction_eval, eval_dilateMvPolynomial]
      using hpush p hp f hf.continuous hf.differentiableOn
  have hr (r : Radius) : polynomialEssentialPower p Φ ≤ polynomialDilationErrorPower μ p r.val := by
    let K := polynomialDilationAction Φ r.val
    have hK : PolynomialActionCompact m d p K := polynomialDilationAction_compact hp hd hΦ hC hpoly r
    have hk : ∀ Q, DifferentiableOn ℂ (K Q) (polydisc m) := polynomialDilationAction_differentiable hd r.val
    refine le_trans (iInf_le _ ⟨K, hK, hk⟩) ?_
    apply iSup_mono
    intro Q
    exact (he r Q.val).le
  have hlim : polynomialEssentialPower p Φ ≤
      Filter.limsup (fun n => polynomialDilationErrorPower μ p (radii n).val) atTop :=
    le_limsup_of_le (by isBoundedDefault) (fun _ hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact (hr (radii n)).trans hn)
  refine hlim.trans ?_
  rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
  exact le_iInf fun n => @polynomial_dilation_error_limsup_le_each_collar d μ hfinite
    p (radii n).val hp (radii n).property.1.le (radii n).property.2

set_option maxHeartbeats 600000 in
theorem collar_le_polynomialEssentialPower {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    (⨅ n, polynomialCollarPower ((torusMeasure m).map W) p (radii n).val) ≤
      ((((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p))) /
        (ENNReal.ofReal (1 / 2)) ^ p) * polynomialEssentialPower p Φ := by
  let A := (((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p)))
  let α := (ENNReal.ofReal (1 / 2)) ^ p
  have hA0 : A ≠ 0 := by dsimp [A]; positivity
  have hAfin : A ≠ ∞ := by dsimp [A]; finiteness
  have hα0 : α ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  have hαfin : α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  change _ ≤ (A / α) * polynomialEssentialPower p Φ
  unfold polynomialEssentialPower
  rw [ENNReal.mul_iInf_of_ne ((ENNReal.div_pos hA0 hαfin).ne') (ENNReal.div_ne_top hAfin hα0)]
  apply le_iInf
  intro K
  let E := ⨆ Q : {Q : MvPolynomial (Fin (d + 1)) ℂ // polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1},
    polyHardy p (fun z => MvPolynomial.eval (Φ z) Q.val - K.val Q.val z)
  have hE (Q : MvPolynomial (Fin (d + 1)) ℂ)
      (hq : polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1) :
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - K.val Q z) ≤ E :=
    le_iSup (fun P : {P : MvPolynomial (Fin (d + 1)) ℂ // polyHardy p (fun w => MvPolynomial.eval w P) ≤ 1} =>
      polyHardy p (fun z => MvPolynomial.eval (Φ z) P.val - K.val P.val z)) ⟨Q, hq⟩
  refine (polynomialCollarPower_limit_le_compact_distance hp hd hΦ hσ ht K.property.1
    K.property.2 hE).trans_eq ?_
  change _ = (A / α) * E
  simp only [ENNReal.div_eq_inv_mul, A, α]
  ac_rfl

end

end PolydiscLean
