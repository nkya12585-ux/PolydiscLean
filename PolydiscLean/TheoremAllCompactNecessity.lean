import PolydiscLean.TheoremAllNecessity

open AddCircle MeasureTheory Filter Finset Set Metric
open scoped ENNReal Topology ComplexConjugate

namespace PolydiscLean
noncomputable section

theorem polyHardy_comp_le_compact_split {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hcΦ : ContinuousOn Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {C_bd ε_c : ℝ≥0∞} (hC : C_bd ≠ ∞) (hε : ε_c ≠ ∞)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hpoly : ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
        C_bd * polyHardy p (fun w => MvPolynomial.eval w Q))
    (hcomp : ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) ≤
        ε_c * polyHardy p (fun w => MvPolynomial.eval w Q))
    {f : (Fin (d + 1) → ℂ) → ℂ}
    (hcf : ContinuousOn f (closedPolydisc (d + 1)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ Q : MvPolynomial (Fin (d + 1)) ℂ,
      ∀ w ∈ closedPolydisc (d + 1), ‖f w - MvPolynomial.eval w Q‖ ≤ ε) :
    polyHardy p (f ∘ Φ) ≤
      ((2 : ℝ≥0∞) ^ (max 1 p)) ^ 3 *
        (ε_c * polyHardy p f + C_bd * polyHardy p (fun w => f ((ρ : ℂ) • w))) := by
  let K2 : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (max 1 p)
  have hK2 : K2 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hK2_pow3 : K2 ^ 3 ≠ ∞ := ENNReal.pow_ne_top hK2
  have hΦ_closed : MapsTo Φ (polydisc m) (closedPolydisc (d + 1)) :=
    fun z hz k => (hΦ hz k).le
  have hsmul_cont : Continuous (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) :=
    continuous_pi fun k => continuous_const.mul (continuous_apply k)
  have hsmul_closed : MapsTo (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w)
      (polydisc (d + 1)) (closedPolydisc (d + 1)) := by
    intro w hw k
    change ‖(ρ : ℂ) * w k‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans (hw k).le
  have hpoly_sub : ContinuousOn f (polydisc (d + 1)) :=
    hcf.mono (fun w hw k => (hw k).le)
  let M_err : ℝ≥0∞ := K2 + K2 ^ 3 * (ε_c + C_bd)
  have hMerr_ne : M_err ≠ ∞ := by
    unfold M_err
    exact ENNReal.add_ne_top.mpr ⟨hK2, ENNReal.mul_ne_top hK2_pow3 (ENNReal.add_ne_top.mpr ⟨hε, hC⟩)⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  set M0 : ℝ := M_err.toReal + 1
  have hM0 : 0 < M0 := by positivity
  have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  set ε_u : ℝ := ((δ : ℝ) / M0) ^ (1 / p)
  have hεu : 0 < ε_u := Real.rpow_pos_of_pos (div_pos hδr hM0) _
  obtain ⟨Q, hQ⟩ := happrox ε_u hεu
  have hcQ : ContinuousOn (fun w : Fin (d + 1) → ℂ => MvPolynomial.eval w Q) (polydisc (d + 1)) :=
    (differentiable_mvPolynomial_eval Q).continuous.continuousOn
  have hcQ_dil : ContinuousOn (fun w : Fin (d + 1) → ℂ => MvPolynomial.eval ((ρ : ℂ) • w) Q)
      (polydisc (d + 1)) := hcQ.comp hsmul_cont.continuousOn (fun w hw k => by
    change ‖(ρ : ℂ) * w k‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans_lt (hw k))
  have hcΦQ : ContinuousOn (fun z => MvPolynomial.eval (Φ z) Q) (polydisc m) :=
    hcQ.comp hcΦ hΦ
  have hcΦQ_dil : ContinuousOn (fun z => MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) (polydisc m) :=
    hcQ.comp (hsmul_cont.continuousOn.comp hcΦ hΦ) (fun z hz k => by
      change ‖(ρ : ℂ) * Φ z k‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans_lt (hΦ hz k))
  let E : ℝ≥0∞ := ENNReal.ofReal ε_u ^ p
  have hE_eq : E = ENNReal.ofReal ((δ : ℝ) / M0) := by
    unfold E
    rw [ENNReal.ofReal_rpow_of_nonneg hεu.le hp.le]
    congr 1
    dsimp only [ε_u]
    rw [← Real.rpow_mul (div_pos hδr hM0).le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have h1 : polyHardy p (f ∘ Φ) ≤ K2 * (polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) + E) := by
    have hsplit : f ∘ Φ = fun z => MvPolynomial.eval (Φ z) Q + (f (Φ z) - MvPolynomial.eval (Φ z) Q) := by
      ext z; simp
    rw [hsplit]
    have hadd := polyHardy_add hp hcΦQ ((hcf.comp hcΦ hΦ_closed).sub hcΦQ)
    have herr : polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) ≤ E :=
      polyHardy_const_le hp hεu.le fun z hz => hQ (Φ z) (hΦ_closed hz)
    exact hadd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) zero_le)
  have h2 : polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
      K2 * (ε_c * polyHardy p (fun w => MvPolynomial.eval w Q) +
        C_bd * polyHardy p (fun w => MvPolynomial.eval ((ρ : ℂ) • w) Q)) := by
    have hsplit : (fun z => MvPolynomial.eval (Φ z) Q) =
        fun z => (MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) +
          MvPolynomial.eval ((ρ : ℂ) • Φ z) Q := by
      ext z; simp
    rw [hsplit]
    have hadd := polyHardy_add hp (hcΦQ.sub hcΦQ_dil) hcΦQ_dil
    have hpoly_d : polyHardy p (fun z => MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) ≤
        C_bd * polyHardy p (fun w => MvPolynomial.eval ((ρ : ℂ) • w) Q) := by
      simpa only [eval_mvPolyDilate] using hpoly (mvPolyDilate (ρ : ℂ) Q)
    exact hadd.trans (mul_le_mul_of_nonneg_left (add_le_add (hcomp Q) hpoly_d) zero_le)
  have h3 : polyHardy p (fun w => MvPolynomial.eval w Q) ≤ K2 * (polyHardy p f + E) := by
    have hsplit : (fun w => MvPolynomial.eval w Q) = fun w => f w + (MvPolynomial.eval w Q - f w) := by
      ext w; simp
    rw [hsplit]
    have hadd := polyHardy_add hp hpoly_sub (hcQ.sub hpoly_sub)
    have herr : polyHardy p (fun w => MvPolynomial.eval w Q - f w) ≤ E :=
      polyHardy_const_le hp hεu.le fun w hw => by
        rw [norm_sub_rev]
        exact hQ w (fun k => (hw k).le)
    exact hadd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) zero_le)
  have h4 : polyHardy p (fun w => MvPolynomial.eval ((ρ : ℂ) • w) Q) ≤
      K2 * (polyHardy p (fun w => f ((ρ : ℂ) • w)) + E) := by
    have hsplit : (fun w => MvPolynomial.eval ((ρ : ℂ) • w) Q) =
        fun w => f ((ρ : ℂ) • w) + (MvPolynomial.eval ((ρ : ℂ) • w) Q - f ((ρ : ℂ) • w)) := by
      ext w; simp
    rw [hsplit]
    have hcf_smul : ContinuousOn (fun w => f ((ρ : ℂ) • w)) (polydisc (d + 1)) :=
      hcf.comp hsmul_cont.continuousOn hsmul_closed
    have hadd := polyHardy_add hp hcf_smul (hcQ_dil.sub hcf_smul)
    have herr : polyHardy p (fun w => MvPolynomial.eval ((ρ : ℂ) • w) Q - f ((ρ : ℂ) • w)) ≤ E :=
      polyHardy_const_le hp hεu.le fun w hw => by
        rw [norm_sub_rev]
        exact hQ _ (hsmul_closed hw)
    exact hadd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) zero_le)
  have hMerr_E : M_err * E ≤ (δ : ℝ≥0∞) := by
    have hMle : M_err ≤ ENNReal.ofReal M0 := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hMerr_ne]
      exact le_self_add
    rw [hE_eq, ← ENNReal.ofReal_coe_nnreal]
    calc
      M_err * ENNReal.ofReal ((δ : ℝ) / M0)
        ≤ ENNReal.ofReal M0 * ENNReal.ofReal ((δ : ℝ) / M0) := mul_le_mul_of_nonneg_right hMle zero_le
      _ = ENNReal.ofReal (M0 * ((δ : ℝ) / M0)) := (ENNReal.ofReal_mul hM0.le).symm
      _ = ENNReal.ofReal (δ : ℝ) := by rw [mul_div_cancel₀ _ hM0.ne']
  calc
    polyHardy p (f ∘ Φ)
      ≤ K2 * (K2 * (ε_c * (K2 * (polyHardy p f + E)) +
          C_bd * (K2 * (polyHardy p (fun w => f ((ρ : ℂ) • w)) + E))) + E) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add (h2.trans ?_) le_rfl) zero_le)
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left h3 zero_le)
              (mul_le_mul_of_nonneg_left h4 zero_le)) zero_le
    _ = K2 ^ 3 * (ε_c * polyHardy p f + C_bd * polyHardy p (fun w => f ((ρ : ℂ) • w))) +
          M_err * E := by
          dsimp only [M_err]; ring
    _ ≤ K2 ^ 3 * (ε_c * polyHardy p f + C_bd * polyHardy p (fun w => f ((ρ : ℂ) • w))) +
          (δ : ℝ≥0∞) := add_le_add le_rfl hMerr_E

lemma windowDenom_dilated_lower {t ρ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ξ u : ℂ} (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) :
    1 - ρ ≤ ‖windowDenom t ξ ((ρ : ℂ) * u)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj (windowNode t ξ) * ((ρ : ℂ) * u))
  rw [norm_one, norm_mul, norm_mul, Complex.norm_conj, node_norm ht1 hξ,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0] at h
  have htr : (1 - t) * (ρ * ‖u‖) ≤ ρ := by
    have h1 : ρ * ‖u‖ ≤ ρ := mul_le_of_le_one_right hρ0 hu
    exact (mul_le_of_le_one_left (mul_nonneg hρ0 (norm_nonneg u)) (by linarith)).trans h1
  unfold windowDenom
  linarith

lemma peakVector_dilation_step {I : Type*} [Fintype I] (L : ℕ) (a t : I → ℝ)
    {s ρ : ℝ} (hs : 0 < s) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht : ∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) (x : ℝ) (v : I → ℂ) :
    ‖peakVector (L + 1) a t x ρ v‖ₑ ≤ ENNReal.ofReal (s / (1 - ρ)) * ‖peakVector L a t x ρ v‖ₑ := by
  have hpt : ∀ i, ‖peakVector (L + 1) a t x ρ v i‖ ≤
      (s / (1 - ρ)) * ‖peakVector L a t x ρ v i‖ := by
    intro i
    change ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1)) (L + 1) * v i‖ ≤
      (s / (1 - ρ)) * ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1)) L * v i‖
    have hpow : windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1)) (L + 1) =
        ((t i : ℂ) / windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1))) *
          windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1)) L := by
      unfold windowPeak; ring
    rw [hpow, mul_assoc, norm_mul, norm_mul]
    have hden := windowDenom_dilated_lower (ht i).1 (ht i).2.2 hρ0 hρ1
      (ξ := boundaryPoint (a i : Circle1)) (u := boundaryPoint (x : Circle1))
      (Circle.norm_coe _) (Circle.norm_coe _).le
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hfac : ‖(t i : ℂ) / windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (x : Circle1))‖ ≤
        s / (1 - ρ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht i).1]
      exact div_le_div₀ hs.le (ht i).2.1 h1ρ hden
    exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm : ‖peakVector (L + 1) a t x ρ v‖ ≤ (s / (1 - ρ)) * ‖peakVector L a t x ρ v‖ := by
    have hsr : 0 ≤ s / (1 - ρ) := div_nonneg hs.le (sub_nonneg.mpr hρ1.le)
    rw [← abs_of_nonneg hsr, ← Real.norm_eq_abs, ← norm_smul]
    apply euclidean_norm_mono; intro i
    change ‖peakVector (L + 1) a t x ρ v i‖ ≤ ‖(s / (1 - ρ)) • peakVector L a t x ρ v i‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsr]
    exact hpt i
  have hof := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_mul (div_nonneg hs.le (sub_nonneg.mpr hρ1.le)), ofReal_norm, ofReal_norm] at hof
  exact hof

open Classical in
lemma expandedVector_rho_le_one {I : Type*} [Fintype I] (k : ℕ) (a t : I → ℝ)
    (ht : ∀ i, 0 < t i) {x ρ : ℝ} (hρ1 : ρ ≤ 1) (v : I → ℂ) :
    ‖expandedVector k a t x ρ v‖ₑ ≤ ‖expandedVector k a t x 1 v‖ₑ := by
  have hnorm : ‖expandedVector k a t x ρ v‖ ≤ ‖expandedVector k a t x 1 v‖ := by
    apply euclidean_norm_mono
    intro i
    change ‖if (x, ρ) ∈ polarWindow (a i) (t i) (2 ^ k) then v i else 0‖ ≤
      ‖if (x, 1) ∈ polarWindow (a i) (t i) (2 ^ k) then v i else 0‖
    by_cases hmem : (x, ρ) ∈ polarWindow (a i) (t i) (2 ^ k)
    · have hmin : (0 : ℝ) ≤ min ((2 : ℝ) ^ k * t i) 1 :=
        le_min (mul_nonneg (by positivity) (ht i).le) zero_le_one
      have h1 : (x, (1 : ℝ)) ∈ polarWindow (a i) (t i) (2 ^ k) :=
        ⟨hmem.1, by simpa using hmin⟩
      simp [hmem, h1]
    · simp [hmem]
  have hof := ENNReal.ofReal_le_ofReal hnorm
  rwa [ofReal_norm, ofReal_norm] at hof

lemma piFinSuccAbove_symm_coord {d : ℕ} (j : Fin (d + 1)) (x : Circle1) (u' : Torus d) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j).symm (x, u') j = x ∧
    j.removeNth ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j).symm (x, u')) = u' := by
  constructor
  · exact Fin.insertNth_apply_same (α := fun _ => Circle1) j x u'
  · ext i
    exact Fin.insertNth_apply_succAbove (α := fun _ => Circle1) j x u' i

theorem peakVector_boundary_pin_rho {d : ℕ} {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1)
    (L : ℕ) (hL : 1 < (L : ℝ) * r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {N : ℕ} (j : Fin (d + 1)) (a t : Fin N → ℝ) (ρ : ℝ),
      0 ≤ ρ → ρ ≤ 1 →
      (∀ i, 0 < t i ∧ t i ≤ 1) →
      (P : Fin N → MvPolynomial (Fin d) ℂ) →
      ∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) ≤
        K * arcFamilyPower ((torusMeasure d).map boundaryValues) p (fun i => expandedArc (a i) (t i) 1)
          (fun i w => MvPolynomial.eval w (P i)) := by
  have hp : 0 < p := hr.trans hrp
  have hr2 : r < 2 := by linarith
  obtain ⟨C_m, hC_m, H_m⟩ := eq_max hr hrp hr2
  let q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((L : ℝ) * r - 1)))
  have hq : q < 1 := by
    unfold q
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (windowTail_geometric_ratio hL).2 |>.trans_eq ENNReal.ofReal_one
  have hqsum : (∑' k, q ^ k) ≠ ∞ := ((tsum_geometric_lt_top (r := q)).mpr hq).ne
  let D : ℝ≥0∞ := ENNReal.ofReal ((6 : ℝ) ^ ((L : ℝ) * r))
  let A : ℝ≥0∞ := C_m ^ (r / p) * 2
  let K_r : ℝ≥0∞ := D * A * (∑' k, q ^ k)
  have hK_r : K_r ≠ ∞ := by
    have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC_m) (by finiteness)
    unfold K_r D
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hqsum
  refine ⟨K_r ^ (p / r), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_r, ?_⟩
  intro N j a t ρ hρ0 hρ1 ht P
  let ν : Measure (Fin d → ℂ) := (torusMeasure d).map boundaryValues
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let v : Fin N → (Fin d → ℂ) → ℂ := fun i w => MvPolynomial.eval w (P i)
  have hv : ∀ i, Measurable (v i) := fun i => (differentiable_mvPolynomial_eval (P i)).continuous.measurable
  let F : (Fin d → ℂ) × Circle1 → ℝ≥0∞ := fun z =>
    ‖peakVector L a t (arcRepresentative z.2) ρ (fun i => v i z.1)‖ₑ ^ p
  have hF_meas : Measurable F := by
    have hcomp : ∀ i, Measurable (fun z : (Fin d → ℂ) × Circle1 =>
        windowPeak (t i) (boundaryPoint (a i : Circle1))
          ((ρ : ℂ) * boundaryPoint (arcRepresentative z.2 : Circle1)) L * v i z.1) := by
      intro i
      simp_rw [arcRepresentative_coe]
      have hbc : Continuous (fun z : (Fin d → ℂ) × Circle1 =>
          windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint z.2)) :=
        continuous_const.sub (continuous_const.mul
          (continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp continuous_snd)))
      exact ((measurable_const.div hbc.measurable).pow_const L).mul ((hv i).comp measurable_fst)
    have heq : F = fun z => (∑ i : Fin N, ‖windowPeak (t i) (boundaryPoint (a i : Circle1))
        ((ρ : ℂ) * boundaryPoint (arcRepresentative z.2 : Circle1)) L * v i z.1‖ₑ ^ 2) ^ (p / 2) := by
      ext z
      exact euclidean_enorm_power _ hp.le
    rw [heq]
    exact (Finset.measurable_sum _ fun i _ => (hcomp i).eNorm.pow_const 2).pow_const _
  have hF_eq : (∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
      (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1)) =
      ∫⁻ z : (Fin d → ℂ) × Circle1, F z ∂ν.prod haar1 := by
    let G : Circle1 × (Fin d → ℂ) → ℝ≥0∞ := fun a => F (a.2, a.1)
    have hmG : Measurable G := hF_meas.comp (measurable_snd.prodMk measurable_fst)
    let H : Circle1 × Torus d → ℝ≥0∞ := fun a => G (a.1, boundaryValues a.2)
    have hmH : Measurable H :=
      hmG.comp (measurable_fst.prodMk ((measurable_boundaryValues d).comp measurable_snd))
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j)
        (torusMeasure (d + 1)) (haar1.prod (torusMeasure d)) :=
      measurePreserving_piFinSuccAbove (fun _ => haar1) j
    calc
      (∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1))
        = ∫⁻ u : Torus (d + 1), H (u j, j.removeNth u) ∂torusMeasure (d + 1) := rfl
      _ = ∫⁻ a : Circle1 × Torus d, H a ∂haar1.prod (torusMeasure d) := hmp.lintegral_comp hmH
      _ = ∫⁻ w : Torus d, ∫⁻ x : Circle1, G (x, boundaryValues w) ∂haar1 ∂torusMeasure d := by
            rw [lintegral_prod_symm H hmH.aemeasurable]
      _ = ∫⁻ y : Fin d → ℂ, ∫⁻ x : Circle1, G (x, y) ∂haar1 ∂ν := by
            rw [lintegral_map hmG.lintegral_prod_left (measurable_boundaryValues d)]
      _ = ∫⁻ z : (Fin d → ℂ) × Circle1, F z ∂ν.prod haar1 := by
            rw [lintegral_prod F hF_meas.aemeasurable]
  let R_c := (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v) ^ (r / p)
  have hm_exp : ∀ k, Measurable (fun z : (Fin d → ℂ) × Circle1 =>
      ‖expandedVector k a t (arcRepresentative z.2) ρ (fun i => v i z.1)‖ₑ) := fun k =>
    measurable_expandedVector_enorm a t k (arcRepresentative_measurable.comp measurable_snd)
      measurable_const (fun i => (hv i).comp measurable_fst)
  have hb (k : ℕ) : (∫⁻ z : (Fin d → ℂ) × Circle1,
        ‖expandedVector k a t (arcRepresentative z.2) ρ (fun i => v i z.1)‖ₑ ^ p ∂ν.prod haar1) ^ (r / p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ k) * ((A * R_c) * 1) := by
    have hle1 : (∫⁻ z : (Fin d → ℂ) × Circle1,
        ‖expandedVector k a t (arcRepresentative z.2) ρ (fun i => v i z.1)‖ₑ ^ p ∂ν.prod haar1) ≤
        ∫⁻ z : (Fin d → ℂ) × Circle1,
          ‖expandedVector k a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ ^ p ∂ν.prod haar1 :=
      lintegral_mono fun z => ENNReal.rpow_le_rpow
        (expandedVector_rho_le_one k a t (fun i => (ht i).1) hρ1 _) hp.le
    refine (ENNReal.rpow_le_rpow hle1 (by positivity)).trans ?_
    rw [boundary_expanded_power ν a t (fun i => (ht i).1) k hp.le v hv]
    have b := ENNReal.rpow_le_rpow (H_m ν N a t v (2 ^ k) (one_le_pow₀ (by norm_num)) ht)
      (show 0 ≤ r / p by positivity)
    have e : (p / r) * (r / p) = 1 := by field_simp
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, e, ENNReal.rpow_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at b
    exact b.trans_eq (by unfold A R_c; ring)
  have hgeom := polar_peak_geometric_integral (ν.prod haar1) L a t ht hr hr1 hrp.le
    (fun z => arcRepresentative z.2) (fun _ => ρ) (ae_of_all _ fun _ => ⟨hρ0, hρ1⟩)
    (fun z i => v i z.1) hm_exp (A * R_c) (fun _ => 1) hb
  have hgeom_mul : (∫⁻ z : (Fin d → ℂ) × Circle1, F z ∂ν.prod haar1) ^ (r / p) ≤ K_r * R_c := by
    simpa [K_r, D, ENNReal.tsum_mul_left, q, mul_assoc, mul_left_comm, mul_comm] using hgeom
  have hpow := ENNReal.rpow_le_rpow hgeom_mul (show 0 ≤ p / r by positivity)
  have e1 : (r / p) * (p / r) = 1 := by field_simp
  rw [← ENNReal.rpow_mul, e1, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hpow
  have hRc_pow : R_c ^ (p / r) = arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v := by
    unfold R_c
    rw [← ENNReal.rpow_mul, e1, ENNReal.rpow_one]
  rw [hRc_pow] at hpow
  have harc : arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v ≤
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v := by
    unfold arcFamilyPower
    apply lintegral_mono; intro w
    dsimp only
    apply lintegral_mono; intro x
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply Finset.sum_le_sum; intro i _
    exact Set.indicator_le_indicator_of_subset (circleArc_subset_expandedArc (a i) (t i) (ht i).2) (fun _ => zero_le) x
  rw [hF_eq]
  exact hpow.trans (mul_le_mul_of_nonneg_left harc zero_le)

lemma mix_comp {m n N : ℕ} (F : Fin N → (Fin n → ℂ) → ℂ) (g : (Fin m → ℂ) → (Fin n → ℂ))
    (s : Fin N → Bool) :
    mix (fun i => F i ∘ g) s = mix F s ∘ g := rfl

lemma mix_continuousOn {d N : ℕ} (F : Fin N → (Fin (d + 1) → ℂ) → ℂ)
    (hcF : ∀ i, ContinuousOn (F i) (closedPolydisc (d + 1))) (s : Fin N → Bool) :
    ContinuousOn (mix F s) (closedPolydisc (d + 1)) := by
  have hsum : ∀ S : Finset (Fin N),
      ContinuousOn (fun w => ∑ i ∈ S, if s i then F i w else -F i w)
        (closedPolydisc (d + 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact continuousOn_const
    | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        have hterm : ContinuousOn (fun w => if s a then F a w else -F a w)
            (closedPolydisc (d + 1)) := by
          cases s a
          · exact (hcF a).neg
          · exact hcF a
        exact hterm.add ih
  change ContinuousOn (fun w => ∑ i ∈ Finset.univ, if s i then F i w else -F i w)
    (closedPolydisc (d + 1))
  exact hsum Finset.univ

theorem vectorHardy_polynomialWindowPeak_dilated_le {d N : ℕ} {p : ℝ} (hp : 0 < p)
    (j : Fin (d + 1)) (a t : Fin N → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) (P : Fin N → MvPolynomial (Fin d) ℂ) :
    let G_ρ : Fin N → (Fin (d + 1) → ℂ) → ℂ := fun i w =>
      polynomialWindowPeak j (a i) (t i) L (P i) ((ρ : ℂ) • w)
    vectorHardy p G_ρ ≤ (khLow p * khHigh ⌈p / 2⌉₊) *
      ∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
        (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) := by
  dsimp only
  let G_ρ : Fin N → (Fin (d + 1) → ℂ) → ℂ := fun i w =>
    polynomialWindowPeak j (a i) (t i) L (P i) ((ρ : ℂ) • w)
  have hsmul_cont : Continuous (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) :=
    continuous_pi fun k => continuous_const.mul (continuous_apply k)
  have hsmul_diff : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) :=
    differentiable_pi.mpr fun k => (differentiable_const (ρ : ℂ)).mul (differentiable_apply k)
  have hsmul_maps_closed : MapsTo (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w)
      (closedPolydisc (d + 1)) (closedPolydisc (d + 1)) := by
    intro w hw k
    change ‖(ρ : ℂ) * w k‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans (hw k)
  have hsmul_maps : MapsTo (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w)
      (polydisc (d + 1)) (polydisc (d + 1)) := by
    intro w hw k
    change ‖(ρ : ℂ) * w k‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans_lt (hw k)
  have hcG : ∀ i, ContinuousOn (G_ρ i) (closedPolydisc (d + 1)) := fun i =>
    (polynomialWindowPeak_continuousOn j (ht i).1 (ht i).2 L (P i)).comp hsmul_cont.continuousOn hsmul_maps_closed
  have hdG : ∀ i, DifferentiableOn ℂ (G_ρ i) (polydisc (d + 1)) := fun i =>
    (polynomialWindowPeak_differentiableOn j (ht i).1 (ht i).2 L (P i)).comp hsmul_diff.differentiableOn hsmul_maps
  have hkh := hardy_kh hp ⌈p / 2⌉₊ (Nat.le_ceil _) hdG
  let N_b : ℝ≥0∞ := (Fintype.card (Fin N → Bool) : ℝ≥0∞)
  have hNz : N_b ≠ 0 := by unfold N_b; positivity
  have hNfin : N_b ≠ ∞ := by unfold N_b; finiteness
  let v_b : Torus (d + 1) → Fin N → ℂ := fun u i =>
    windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (arcRepresentative (u j) : ℝ)) L *
      MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i)
  have hsig_bd : ∀ s : Fin N → Bool, polyHardy p (mix G_ρ s) ≤ signPower (torusMeasure (d + 1)) p v_b s := by
    intro s
    have hcm : ContinuousOn (mix G_ρ s) (closedPolydisc (d + 1)) :=
      mix_continuousOn G_ρ hcG s
    have hdm : DifferentiableOn ℂ (mix G_ρ s) (polydisc (d + 1)) := mix_diff hdG s
    rw [hardy_closed_boundary hdm hcm hp]
    simp_rw [ray_one_eq_boundaryValues]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j
    have hmp : MeasurePreserving e (torusMeasure (d + 1)) (haar1.prod (torusMeasure d)) :=
      measurePreserving_piFinSuccAbove (fun _ => haar1) j
    let Φ_L : Torus (d + 1) → ℝ≥0∞ := fun u => ‖mix G_ρ s (boundaryValues u)‖ₑ ^ p
    let Φ_R : Torus (d + 1) → ℝ≥0∞ := fun u => ‖walk (v_b u) s‖ₑ ^ p
    have hmL : Measurable Φ_L := by
      have hcL : Continuous (fun u : Torus (d + 1) => mix G_ρ s (boundaryValues u)) :=
        hcm.comp_continuous (continuous_pi fun k => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply k))
          (fun u k => (Circle.norm_coe _).le)
      exact hcL.measurable.eNorm.pow_const p
    have hmR : Measurable Φ_R := by
      have hm_vb : ∀ i, Measurable (fun u : Torus (d + 1) => v_b u i) := by
        intro i
        dsimp only [v_b]
        simp_rw [arcRepresentative_coe]
        have hc_num : Continuous (fun u : Torus (d + 1) =>
            windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j)) L *
              MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i)) := by
          have hden : Continuous (fun u : Torus (d + 1) =>
              windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j))) :=
            continuous_const.sub (continuous_const.mul
              (continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))))
          have hne : ∀ u : Torus (d + 1), windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j)) ≠ 0 := by
            intro u
            have hb : ‖boundaryPoint (u j)‖ = 1 := Circle.norm_coe _
            exact norm_pos_iff.mp ((ht i).1.trans_le (window_denom_lower (ht i).1 (ht i).2 (Circle.norm_coe _) (by
              rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)))
          have hp_cont : Continuous (fun u : Torus (d + 1) =>
              windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j)) L) :=
            (continuous_const.div hden hne).pow L
          have hrem_cont : Continuous (fun u : Torus (d + 1) =>
              MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i)) :=
            (differentiable_mvPolynomial_eval (P i)).continuous.comp
              (continuous_pi fun k => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply (j.succAbove k)))
          exact hp_cont.mul hrem_cont
        exact hc_num.measurable
      have hw : Measurable (fun u => walk (v_b u) s) := by
        unfold walk signed
        exact Finset.measurable_sum _ fun i _ => by cases s i <;> simp [hm_vb i, (hm_vb i).neg]
      exact hw.eNorm.pow_const p
    have hmL' : Measurable (fun a : Circle1 × Torus d => Φ_L (e.symm a)) := hmL.comp e.symm.measurable
    have hmR' : Measurable (fun a : Circle1 × Torus d => Φ_R (e.symm a)) := hmR.comp e.symm.measurable
    change (∫⁻ u, Φ_L u ∂torusMeasure (d + 1)) ≤ ∫⁻ u, Φ_R u ∂torusMeasure (d + 1)
    rw [← hmp.symm.lintegral_comp hmL, ← hmp.symm.lintegral_comp hmR,
      lintegral_prod _ hmL'.aemeasurable, lintegral_prod _ hmR'.aemeasurable]
    apply lintegral_mono; intro x
    let Q_x : (Fin d → ℂ) → ℂ := fun z' =>
      ∑ i : Fin N, if s i then
        (windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint x) L *
          MvPolynomial.eval z' (P i))
      else -(windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint x) L *
        MvPolynomial.eval z' (P i))
    have hdQ : Differentiable ℂ Q_x := by
      apply Differentiable.fun_sum
      intro i _
      have hterm : Differentiable ℂ (fun z' : Fin d → ℂ =>
          windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint x) L *
            MvPolynomial.eval z' (P i)) :=
        (differentiable_mvPolynomial_eval (P i)).const_mul _
      cases s i
      · exact hterm.neg
      · exact hterm
    have hcQ : ContinuousOn Q_x (closedPolydisc d) := hdQ.continuous.continuousOn
    have hdQ_dil : DifferentiableOn ℂ (fun z' => Q_x ((ρ : ℂ) • z')) (polydisc d) :=
      (hdQ.comp (differentiable_pi.mpr fun k =>
        (differentiable_const (ρ : ℂ)).mul (differentiable_apply k))).differentiableOn
    have hcQ_dil : ContinuousOn (fun z' => Q_x ((ρ : ℂ) • z')) (closedPolydisc d) :=
      (hdQ.continuous.comp (continuous_pi fun k => continuous_const.mul (continuous_apply k))).continuousOn
    have hptL : ∀ u' : Torus d, Φ_L (e.symm (x, u')) = ‖Q_x ((ρ : ℂ) • ray u' 1)‖ₑ ^ p := by
      intro u'
      have hcoord := piFinSuccAbove_symm_coord j x u'
      have hbd_j : boundaryValues (e.symm (x, u')) j = boundaryPoint x := by
        change boundaryPoint (e.symm (x, u') j) = boundaryPoint x
        rw [hcoord.1]
      have hbd_rem : j.removeNth ((ρ : ℂ) • boundaryValues (e.symm (x, u'))) = (ρ : ℂ) • ray u' 1 := by
        ext k
        have hk : (e.symm (x, u')) (j.succAbove k) = u' k := congrFun hcoord.2 k
        have hray : ray u' 1 k = boundaryValues u' k := congrFun (ray_one_eq_boundaryValues u') k
        change (ρ : ℂ) * boundaryPoint ((e.symm (x, u')) (j.succAbove k)) = (ρ : ℂ) * ray u' 1 k
        rw [hk, hray]
        rfl
      have hval : mix G_ρ s (boundaryValues (e.symm (x, u'))) = Q_x ((ρ : ℂ) • ray u' 1) := by
        change (∑ i : Fin N, signed (fun i => G_ρ i (boundaryValues (e.symm (x, u')))) s i) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : G_ρ i (boundaryValues (e.symm (x, u'))) =
            windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint x) L *
              MvPolynomial.eval ((ρ : ℂ) • ray u' 1) (P i) := by
          change polynomialWindowPeak j (a i) (t i) L (P i) ((ρ : ℂ) • boundaryValues (e.symm (x, u'))) = _
          dsimp only [polynomialWindowPeak]
          rw [Pi.smul_apply, smul_eq_mul, hbd_j, hbd_rem]
        cases hsi : s i
        · simp [signed, hsi, hsub]
        · simp [signed, hsi, hsub]
      change ‖mix G_ρ s (boundaryValues (e.symm (x, u')))‖ₑ ^ p = ‖Q_x ((ρ : ℂ) • ray u' 1)‖ₑ ^ p
      rw [hval]
    have hptR : ∀ u' : Torus d, Φ_R (e.symm (x, u')) = ‖Q_x (ray u' 1)‖ₑ ^ p := by
      intro u'
      have hcoord := piFinSuccAbove_symm_coord j x u'
      have hval : walk (v_b (e.symm (x, u'))) s = Q_x (ray u' 1) := by
        change (∑ i : Fin N, signed (v_b (e.symm (x, u'))) s i) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : v_b (e.symm (x, u')) i =
            windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint x) L *
              MvPolynomial.eval (ray u' 1) (P i) := by
          dsimp only [v_b]
          rw [hcoord.1, hcoord.2, arcRepresentative_coe, ← ray_one_eq_boundaryValues u']
        cases hsi : s i
        · simp [signed, hsi, hsub]
        · simp [signed, hsi, hsub]
      change ‖walk (v_b (e.symm (x, u'))) s‖ₑ ^ p = ‖Q_x (ray u' 1)‖ₑ ^ p
      rw [hval]
    calc (∫⁻ u' : Torus d, Φ_L (e.symm (x, u')) ∂torusMeasure d)
      = ∫⁻ u' : Torus d, ‖Q_x ((ρ : ℂ) • ray u' 1)‖ₑ ^ p ∂torusMeasure d :=
          lintegral_congr hptL
      _ = polyHardy p (fun z' => Q_x ((ρ : ℂ) • z')) :=
          (hardy_closed_boundary hdQ_dil hcQ_dil hp).symm
      _ ≤ polyHardy p Q_x := polyHardy_dilation_le hρ0 hρ1 Q_x
      _ = ∫⁻ u' : Torus d, ‖Q_x (ray u' 1)‖ₑ ^ p ∂torusMeasure d :=
          hardy_closed_boundary hdQ.differentiableOn hcQ hp
      _ = ∫⁻ u' : Torus d, Φ_R (e.symm (x, u')) ∂torusMeasure d :=
          lintegral_congr fun u' => (hptR u').symm
  have hvb_meas : ∀ s : Fin N → Bool, AEMeasurable (fun u => ‖walk (v_b u) s‖ₑ ^ p) (torusMeasure (d + 1)) := by
    intro s
    have hm_vb : ∀ i, Measurable (fun u : Torus (d + 1) => v_b u i) := by
      intro i; dsimp only [v_b]; simp_rw [arcRepresentative_coe]
      have hden : Continuous (fun u : Torus (d + 1) =>
          windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j))) :=
        continuous_const.sub (continuous_const.mul
          (continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))))
      have hne : ∀ u : Torus (d + 1), windowDenom (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j)) ≠ 0 := fun u => by
        have hb : ‖boundaryPoint (u j)‖ = 1 := Circle.norm_coe _
        exact norm_pos_iff.mp ((ht i).1.trans_le (window_denom_lower (ht i).1 (ht i).2 (Circle.norm_coe _) (by
          rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]; exact hρ1)))
      have hp_cont : Continuous (fun u : Torus (d + 1) =>
          windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ : ℂ) * boundaryPoint (u j)) L) :=
        (continuous_const.div hden hne).pow L
      have hrem_cont : Continuous (fun u : Torus (d + 1) =>
          MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i)) :=
        (differentiable_mvPolynomial_eval (P i)).continuous.comp
          (continuous_pi fun k => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply (j.succAbove k)))
      exact (hp_cont.mul hrem_cont).measurable
    have hw_meas : Measurable (fun u => walk (v_b u) s) := by
      unfold walk signed
      exact Finset.measurable_sum _ fun i _ => by
        cases s i
        · exact (hm_vb i).neg
        · exact hm_vb i
    exact (hw_meas.eNorm.pow_const p).aemeasurable
  have hkh_vb := (kh_integral (torusMeasure (d + 1)) p hp ⌈p / 2⌉₊ (Nat.le_ceil _) v_b hvb_meas).2
  have hpow_eq : vectorPower (torusMeasure (d + 1)) p v_b =
      ∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
        (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) := by
    rw [vectorPower_euclidean _ hp.le]
    rfl
  have hmul : N_b * vectorHardy p G_ρ ≤ N_b * ((khLow p * khHigh ⌈p / 2⌉₊) * vectorPower (torusMeasure (d + 1)) p v_b) := by
    calc
      N_b * vectorHardy p G_ρ
        ≤ khLow p * ∑ s, polyHardy p (mix G_ρ s) := hkh.1
      _ ≤ khLow p * ∑ s, signPower (torusMeasure (d + 1)) p v_b s :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hsig_bd s) zero_le
      _ ≤ khLow p * (khHigh ⌈p / 2⌉₊ * N_b * vectorPower (torusMeasure (d + 1)) p v_b) :=
            mul_le_mul_of_nonneg_left hkh_vb zero_le
      _ = N_b * ((khLow p * khHigh ⌈p / 2⌉₊) * vectorPower (torusMeasure (d + 1)) p v_b) := by ac_rfl
  rw [← hpow_eq]
  have hcancel := mul_le_mul_of_nonneg_left hmul (zero_le : 0 ≤ N_b⁻¹)
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hNz hNfin, one_mul, one_mul] at hcancel

theorem necessity_compact_of_poly {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hcomp : PolyCompact m d p Φ) :
    Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure (Fin (d + 1) → ℂ) := (torusMeasure m).map W
  let ν : Measure (Fin d → ℂ) := (torusMeasure d).map boundaryValues
  obtain ⟨_, hμ_closed, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  obtain ⟨C_bd, hC_bd, hpoly⟩ := poly_bounded_of_compact hp hd hΦ hcomp
  set r : ℝ := min (1 / 2) (p / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrp : r < p := (min_le_right _ _).trans_lt (half_lt_self hp)
  set L : ℕ := Nat.floor (1 / r) + 2
  have hL : 1 < (L : ℝ) * r := by
    have hlt : 1 / r < (L : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / r)
      dsimp only [L]; push_cast; linarith
    exact (div_lt_iff₀ hr).mp hlt
  have hL1 : 1 < ((L + 1 : ℕ) : ℝ) * r := hL.trans_le (by
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr.le)
  obtain ⟨K_pin0, hK_pin0, H_pin0⟩ := peakVector_boundary_pin_rho (d := d) hr hrp hr1 L hL
  obtain ⟨K_pin1, hK_pin1, H_pin1⟩ := peakVector_boundary_pin_rho (d := d) hr hrp hr1 (L + 1) hL1
  let K_kh : ℝ≥0∞ := khLow p * khHigh ⌈p / 2⌉₊
  have hK_kh : K_kh ≠ ∞ := by unfold K_kh khLow khHigh; finiteness
  let K2 : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (max 1 p)
  have hK2 : K2 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  let C_win : ℝ≥0∞ := ENNReal.ofReal ((2 + Real.pi) ^ (L + 1)) ^ p
  have hC_win : C_win ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  let M_1 : ℝ≥0∞ := C_win * K_kh ^ 3 * (K2 ^ 3 * K_pin1)
  have hM1 : M_1 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_win (ENNReal.pow_ne_top hK_kh))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hK2) hK_pin1)
  let M_2 : ℝ≥0∞ := C_win * K_kh ^ 3 * (K2 ^ 3 * (C_bd * K_pin0))
  have hM2 : M_2 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_win (ENNReal.pow_ne_top hK_kh))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hK2) (ENNReal.mul_ne_top hC_bd hK_pin0))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε₀ hε₀
  let ε : ℝ≥0∞ := min ε₀ 1
  have hε_p : 0 < ε := lt_min hε₀ zero_lt_one
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_ne : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hεc_pos : 0 < (ε / 2) / (M_1 + 1) :=
    ENNReal.div_pos (ENNReal.half_pos hε_p.ne').ne' (ENNReal.add_ne_top.mpr ⟨hM1, ENNReal.one_ne_top⟩)
  let ε_c : ℝ≥0∞ := min ((ε / 2) / (M_1 + 1)) 1
  have hεc_p : 0 < ε_c := lt_min hεc_pos zero_lt_one
  have hεc_ne : ε_c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨ρ, hρ0, hρ1, hcomp_ρ⟩ := eq_compact hp hd hΦ hcomp ε_c hεc_p
  let M2r : ℝ := M_2.toReal + 1
  have hM2r : 0 < M2r := by positivity
  have hε_half_ne : ε / 2 ≠ ∞ := ENNReal.div_ne_top hε_ne (by norm_num)
  have hε_half_pos : 0 < (ε / 2).toReal :=
    ENNReal.toReal_pos (ENNReal.half_pos hε_p.ne').ne' hε_half_ne
  let δ_r : ℝ := ((ε / 2).toReal / M2r) ^ (1 / p)
  have hδr : 0 < δ_r := Real.rpow_pos_of_pos (div_pos hε_half_pos hM2r) _
  let s₀ : ℝ := min 1 ((1 - ρ) * δ_r)
  have hs0 : 0 < s₀ := lt_min zero_lt_one (mul_pos (sub_pos.mpr hρ1) hδr)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) hs0] with s hs_mem hs_pos
  change s ∈ Set.Ioi (0 : ℝ) at hs_pos
  have hs_le_s0 : s ≤ s₀ := hs_mem.2.le
  have hs1 : s ≤ 1 := hs_le_s0.trans (min_le_left _ _)
  have hs_sr : s / (1 - ρ) ≤ δ_r := (div_le_iff₀ (sub_pos.mpr hρ1)).mpr (by
    calc s ≤ (1 - ρ) * δ_r := hs_le_s0.trans (min_le_right _ _)
      _ = δ_r * (1 - ρ) := by ring)
  have hM1_bd : M_1 * ε_c ≤ ε / 2 := by
    calc M_1 * ε_c ≤ (M_1 + 1) * ((ε / 2) / (M_1 + 1)) :=
          mul_le_mul' (le_self_add) (min_le_left _ _)
      _ = ε / 2 := ENNReal.mul_div_cancel (by positivity) (ENNReal.add_ne_top.mpr ⟨hM1, ENNReal.one_ne_top⟩)
  have hM2_bd : M_2 * ENNReal.ofReal (s / (1 - ρ)) ^ p ≤ ε / 2 := by
    have hpow_le : ENNReal.ofReal (s / (1 - ρ)) ^ p ≤ ENNReal.ofReal ((ε / 2).toReal / M2r) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hs_pos.le (sub_nonneg.mpr hρ1.le)) hp.le]
      apply ENNReal.ofReal_le_ofReal
      calc (s / (1 - ρ)) ^ p ≤ δ_r ^ p := Real.rpow_le_rpow (div_nonneg hs_pos.le (sub_nonneg.mpr hρ1.le)) hs_sr hp.le
        _ = (ε / 2).toReal / M2r := by
            dsimp only [δ_r]
            rw [← Real.rpow_mul (div_pos hε_half_pos hM2r).le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hM2_le : M_2 ≤ ENNReal.ofReal M2r := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hM2]
      exact le_self_add
    calc M_2 * ENNReal.ofReal (s / (1 - ρ)) ^ p
      ≤ ENNReal.ofReal M2r * ENNReal.ofReal ((ε / 2).toReal / M2r) := mul_le_mul' hM2_le hpow_le
      _ = ENNReal.ofReal (M2r * ((ε / 2).toReal / M2r)) := (ENNReal.ofReal_mul hM2r.le).symm
      _ = ENNReal.ofReal ((ε / 2).toReal) := by rw [mul_div_cancel₀ _ hM2r.ne']
      _ = ε / 2 := ENNReal.ofReal_toReal hε_half_ne
  have hbound_j : ∀ j : Fin (d + 1),
      DiscWindowTestBound μ ν (fun w => w j) j.removeNth
        (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P)
        p s (M_1 * ε_c + M_2 * ENNReal.ofReal (s / (1 - ρ)) ^ p) := by {
  intro j N a t v ht_w hv
  choose P hP using hv
  have hv_eq : (fun i (x : Fin (d + 1) → ℂ) => v i (j.removeNth x)) =
      fun i (x : Fin (d + 1) → ℂ) => MvPolynomial.eval (j.removeNth x) (P i) := by
    ext i x; rw [hP i]
  have hv_arc : arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v =
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i)) := by
    congr 1; ext i w; rw [hP i]
  rw [hv_eq, hv_arc]
  let G : Fin N → (Fin (d + 1) → ℂ) → ℂ := fun i => polynomialWindowPeak j (a i) (t i) (L + 1) (P i)
  let G_ρ : Fin N → (Fin (d + 1) → ℂ) → ℂ := fun i w => G i ((ρ : ℂ) • w)
  have ht1 : ∀ i, 0 < t i ∧ t i ≤ 1 := fun i => ⟨(ht_w i).1, (ht_w i).2.2⟩
  have hcG : ∀ i, ContinuousOn (G i) (closedPolydisc (d + 1)) := fun i =>
    polynomialWindowPeak_continuousOn j (ht1 i).1 (ht1 i).2 (L + 1) (P i)
  have hdG : ∀ i, DifferentiableOn ℂ (G i) (polydisc (d + 1)) := fun i =>
    polynomialWindowPeak_differentiableOn j (ht1 i).1 (ht1 i).2 (L + 1) (P i)
  have hsmul_cont : Continuous (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) :=
    continuous_pi fun k => continuous_const.mul (continuous_apply k)
  have hsmul_diff : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) :=
    differentiable_pi.mpr fun k => (differentiable_const (ρ : ℂ)).mul (differentiable_apply k)
  have hsmul_maps : MapsTo (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) (polydisc (d + 1)) (polydisc (d + 1)) := by
    intro w hw k
    change ‖(ρ : ℂ) * w k‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans_lt (hw k)
  have hdGρ : ∀ i, DifferentiableOn ℂ (G_ρ i) (polydisc (d + 1)) := fun i =>
    (hdG i).comp hsmul_diff.differentiableOn hsmul_maps
  -- Step A: testPower ≤ C_win * vectorPower μ p (fun w i => G i w)
  have hstepA : testPower p μ (fun i => (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i))
      (fun i x => MvPolynomial.eval (j.removeNth x) (P i)) ≤
      C_win * vectorPower μ p (fun w i => G i w) := by
    unfold testPower
    rw [vectorPower_euclidean _ hp.le, ← lintegral_const_mul' _ _ hC_win]
    apply lintegral_mono_ae
    filter_upwards [hμ_closed] with w hw
    have hCwin_eq : C_win = ENNReal.ofReal ((2 + Real.pi) ^ (L + 1)) ^ p := rfl
    have hind_eq : (∑ i : Fin N, ((fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i)).indicator
        (fun x => ‖MvPolynomial.eval (j.removeNth x) (P i)‖ₑ ^ 2) w) =
        ∑ i : Fin N, ‖WithLp.toLp 2 (fun i => ((fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => MvPolynomial.eval (j.removeNth x) (P i)) w) i‖ₑ ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hwi : w j ∈ discWindow (a i) (t i)
      · have hmem : w ∈ (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i) := hwi
        simp only [Set.indicator_of_mem hmem]
      · have hnot : w ∉ (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i) := hwi
        simp only [Set.indicator_of_notMem hnot, eNorm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [hind_eq, ← euclidean_enorm_power _ hp.le, hCwin_eq, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcoord_le : ∀ i : Fin N,
        ‖((fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => MvPolynomial.eval (j.removeNth x) (P i)) w‖ ≤
        (2 + Real.pi) ^ (L + 1) * ‖WithLp.toLp 2 (fun i => G i w) i‖ := by
      intro i
      by_cases hwi : w j ∈ discWindow (a i) (t i)
      · have hmem : w ∈ (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i) := hwi
        rw [Set.indicator_of_mem hmem]
        have hch := discWindow_chord (ht1 i).2 hwi
        have hpk := peak_lower (ht1 i).1 (ht1 i).2 (show 0 < 1 + Real.pi by positivity)
          (ξ := boundaryPoint (a i : Circle1)) (u := w j) (Circle.norm_coe _) (hw j) hch (L + 1)
        have hfac : (1 : ℝ) ≤ (2 + Real.pi) ^ (L + 1) * ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) (w j) (L + 1)‖ := by
          have h12 : (1 / (2 + Real.pi)) ^ (L + 1) = ((2 + Real.pi) ^ (L + 1))⁻¹ := by
            rw [one_div, inv_pow]
          have hpos2 : (0 : ℝ) < (2 + Real.pi) ^ (L + 1) := by positivity
          calc (1 : ℝ) = (2 + Real.pi) ^ (L + 1) * ((2 + Real.pi) ^ (L + 1))⁻¹ :=
                (mul_inv_cancel₀ hpos2.ne').symm
            _ = (2 + Real.pi) ^ (L + 1) * (1 / (1 + (1 + Real.pi))) ^ (L + 1) := by
                rw [show 1 + (1 + Real.pi) = 2 + Real.pi by ring, h12]
            _ ≤ (2 + Real.pi) ^ (L + 1) * ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) (w j) (L + 1)‖ :=
                mul_le_mul_of_nonneg_left hpk hpos2.le
        change _ ≤ (2 + Real.pi) ^ (L + 1) * ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) (w j) (L + 1) *
            MvPolynomial.eval (j.removeNth w) (P i)‖
        rw [norm_mul, ← mul_assoc]
        calc ‖MvPolynomial.eval (j.removeNth w) (P i)‖
            = 1 * ‖MvPolynomial.eval (j.removeNth w) (P i)‖ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      · have hnot : w ∉ (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i) := hwi
        rw [Set.indicator_of_notMem hnot, norm_zero]
        positivity
    have hnorm_le := euclidean_norm_mono (x := WithLp.toLp 2 fun i =>
        ((fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => MvPolynomial.eval (j.removeNth x) (P i)) w)
      (y := ((2 + Real.pi) ^ (L + 1) : ℝ) • WithLp.toLp 2 (fun i => G i w))
      (fun i => by
        change _ ≤ ‖((2 + Real.pi) ^ (L + 1) : ℝ) • WithLp.toLp 2 (fun i => G i w) i‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < (2 + Real.pi) ^ (L + 1) by positivity)]
        exact hcoord_le i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < (2 + Real.pi) ^ (L + 1) by positivity)] at hnorm_le
    change ‖WithLp.toLp 2 (fun i => ((fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i)).indicator
        (fun x => MvPolynomial.eval (j.removeNth x) (P i)) w)‖ ≤ _ at hnorm_le
    exact hnorm_le
  -- Wait: testPower uses lintegral of (sum indicator norm^2)^(p/2) which equals ‖WithLp.toLp 2 ...‖ₑ^p!
  -- Let's check exact goal of hstepA! (In `testPower`, the integrand IS `(∑ i, ... indicator ... ^ 2) ^ (p / 2)`, which equals `‖WithLp.toLp 2 ...‖ₑ ^ p` by `euclidean_enorm_power`!)
  -- Step B: vectorPower μ p (fun w i => G i w) ≤ K_kh * vectorHardy p (fun i => G i ∘ Φ)
  have hstepB : vectorPower μ p (fun w i => G i w) ≤ K_kh * vectorHardy p (fun i => G i ∘ Φ) :=
    (vector_hardy_pushforward_closed_tests hp hd hΦ hσ ht G hcG hdG).1
  -- Step C: vectorHardy p (fun i => G i ∘ Φ) ≤ K_kh * (K2 ^ 3 * (ε_c * vectorHardy p G + C_bd * vectorHardy p G_ρ))
  let N_b : ℝ≥0∞ := (Fintype.card (Fin N → Bool) : ℝ≥0∞)
  have hNz : N_b ≠ 0 := by unfold N_b; positivity
  have hNfin : N_b ≠ ∞ := by unfold N_b; finiteness
  have hkh_comp := (hardy_kh hp ⌈p / 2⌉₊ (Nat.le_ceil _) (fun i => (hdG i).comp hd hΦ)).1
  have hkh_G := (hardy_kh hp ⌈p / 2⌉₊ (Nat.le_ceil _) hdG).2
  have hkh_Gρ := (hardy_kh hp ⌈p / 2⌉₊ (Nat.le_ceil _) hdGρ).2
  have hmix_split : ∀ sig : Fin N → Bool, polyHardy p (mix (fun i => G i ∘ Φ) sig) ≤
      K2 ^ 3 * (ε_c * polyHardy p (mix G sig) + C_bd * polyHardy p (mix G_ρ sig)) := by
    intro sig
    have hm_eq : mix (fun i => G i ∘ Φ) sig = mix G sig ∘ Φ := mix_comp G Φ sig
    have hmρ_eq : (fun w => mix G sig ((ρ : ℂ) • w)) = mix G_ρ sig :=
      (mix_comp G (fun w : Fin (d + 1) → ℂ => (ρ : ℂ) • w) sig).symm
    have hcf_sig : ContinuousOn (mix G sig) (closedPolydisc (d + 1)) :=
      mix_continuousOn G hcG sig
    have happrox_sig : ∀ ε_u : ℝ, 0 < ε_u → ∃ Q : MvPolynomial (Fin (d + 1)) ℂ,
        ∀ w ∈ closedPolydisc (d + 1), ‖mix G sig w - MvPolynomial.eval w Q‖ ≤ ε_u :=
      uniform_mvPoly_mix G (fun i => polynomialWindowPeak_uniform_mvPoly j (ht1 i).1 (ht1 i).2 (L + 1) (P i)) sig
    rw [hm_eq, ← hmρ_eq]
    exact polyHardy_comp_le_compact_split hp hd.continuousOn hΦ hC_bd hεc_ne hρ0.le hρ1.le
      hpoly (hcomp_ρ ρ le_rfl hρ1) hcf_sig happrox_sig
  have hstepC : vectorHardy p (fun i => G i ∘ Φ) ≤
      K_kh * (K2 ^ 3 * (ε_c * vectorHardy p G + C_bd * vectorHardy p G_ρ)) := by
    have hmul_c : N_b * vectorHardy p (fun i => G i ∘ Φ) ≤
        N_b * (K_kh * (K2 ^ 3 * (ε_c * vectorHardy p G + C_bd * vectorHardy p G_ρ))) := by
      calc N_b * vectorHardy p (fun i => G i ∘ Φ)
        ≤ khLow p * ∑ sig, polyHardy p (mix (fun i => G i ∘ Φ) sig) := hkh_comp
        _ ≤ khLow p * ∑ sig, (K2 ^ 3 * (ε_c * polyHardy p (mix G sig) + C_bd * polyHardy p (mix G_ρ sig))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sig _ => hmix_split sig) zero_le
        _ = khLow p * (K2 ^ 3 * (ε_c * ∑ sig, polyHardy p (mix G sig) +
              C_bd * ∑ sig, polyHardy p (mix G_ρ sig))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ khLow p * (K2 ^ 3 * (ε_c * (khHigh ⌈p / 2⌉₊ * N_b * vectorHardy p G) +
              C_bd * (khHigh ⌈p / 2⌉₊ * N_b * vectorHardy p G_ρ))) := by
              apply mul_le_mul_of_nonneg_left _ zero_le
              apply mul_le_mul_of_nonneg_left _ zero_le
              exact add_le_add (mul_le_mul_of_nonneg_left hkh_G zero_le)
                (mul_le_mul_of_nonneg_left hkh_Gρ zero_le)
        _ = N_b * (K_kh * (K2 ^ 3 * (ε_c * vectorHardy p G + C_bd * vectorHardy p G_ρ))) := by
              dsimp only [K_kh]; ring
    have hcancel := mul_le_mul_of_nonneg_left hmul_c (zero_le : 0 ≤ N_b⁻¹)
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hNz hNfin, one_mul, one_mul] at hcancel
  -- Step D: bound vectorHardy p G and vectorHardy p G_ρ
  have hstepD1 : vectorHardy p G ≤ (K_kh * K_pin1) *
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i)) := by
    have hG_eq : G = fun i w => polynomialWindowPeak j (a i) (t i) (L + 1) (P i) (((1 : ℝ) : ℂ) • w) := by
      ext i w
      change polynomialWindowPeak j (a i) (t i) (L + 1) (P i) w =
        polynomialWindowPeak j (a i) (t i) (L + 1) (P i) (((1 : ℝ) : ℂ) • w)
      rw [Complex.ofReal_one, one_smul]
    have h1 := vectorHardy_polynomialWindowPeak_dilated_le hp j a t ht1 zero_lt_one le_rfl (L + 1) P
    dsimp only at h1
    rw [← hG_eq] at h1
    have h2 := H_pin1 j a t 1 zero_le_one le_rfl ht1 P
    calc vectorHardy p G
      ≤ K_kh * ∫⁻ u : Torus (d + 1), ‖peakVector (L + 1) a t (arcRepresentative (u j)) 1
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) := h1
      _ ≤ K_kh * (K_pin1 * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1)
          (fun i w => MvPolynomial.eval w (P i))) := mul_le_mul_of_nonneg_left h2 zero_le
      _ = _ := by ring
  have hstepD2 : vectorHardy p G_ρ ≤ (K_kh * ENNReal.ofReal (s / (1 - ρ)) ^ p * K_pin0) *
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i)) := by
    have h1 := vectorHardy_polynomialWindowPeak_dilated_le hp j a t ht1 hρ0 hρ1.le (L + 1) P
    have hpt_dil : ∀ u : Torus (d + 1),
        ‖peakVector (L + 1) a t (arcRepresentative (u j)) ρ
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ≤
        ENNReal.ofReal (s / (1 - ρ)) ^ p *
          ‖peakVector L a t (arcRepresentative (u j)) ρ
            (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p := by
      intro u
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact ENNReal.rpow_le_rpow (peakVector_dilation_step L a t hs_pos hρ0.le hρ1 ht_w _ _) hp.le
    have h2 : (∫⁻ u : Torus (d + 1), ‖peakVector (L + 1) a t (arcRepresentative (u j)) ρ
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1)) ≤
        ENNReal.ofReal (s / (1 - ρ)) ^ p * (K_pin0 * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1)
          (fun i w => MvPolynomial.eval w (P i))) := by
      calc (∫⁻ u : Torus (d + 1), ‖peakVector (L + 1) a t (arcRepresentative (u j)) ρ
            (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1))
        ≤ ∫⁻ u : Torus (d + 1), ENNReal.ofReal (s / (1 - ρ)) ^ p *
            ‖peakVector L a t (arcRepresentative (u j)) ρ
              (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) :=
            lintegral_mono hpt_dil
        _ = ENNReal.ofReal (s / (1 - ρ)) ^ p * ∫⁻ u : Torus (d + 1), ‖peakVector L a t (arcRepresentative (u j)) ρ
            (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        _ ≤ _ := mul_le_mul_of_nonneg_left (H_pin0 j a t ρ hρ0.le hρ1.le ht1 P) zero_le
    calc vectorHardy p G_ρ
      ≤ K_kh * ∫⁻ u : Torus (d + 1), ‖peakVector (L + 1) a t (arcRepresentative (u j)) ρ
          (fun i => MvPolynomial.eval (boundaryValues (j.removeNth u)) (P i))‖ₑ ^ p ∂torusMeasure (d + 1) := h1
      _ ≤ K_kh * (ENNReal.ofReal (s / (1 - ρ)) ^ p * (K_pin0 * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1)
          (fun i w => MvPolynomial.eval w (P i)))) := mul_le_mul_of_nonneg_left h2 zero_le
      _ = _ := by ring
  calc testPower p μ (fun i => (fun w : Fin (d + 1) → ℂ => w j) ⁻¹' discWindow (a i) (t i))
        (fun i x => MvPolynomial.eval (j.removeNth x) (P i))
    ≤ C_win * vectorPower μ p (fun w i => G i w) := hstepA
    _ ≤ C_win * (K_kh * vectorHardy p (fun i => G i ∘ Φ)) := mul_le_mul_of_nonneg_left hstepB zero_le
    _ ≤ C_win * (K_kh * (K_kh * (K2 ^ 3 * (ε_c * vectorHardy p G + C_bd * vectorHardy p G_ρ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstepC zero_le) zero_le
    _ ≤ C_win * (K_kh * (K_kh * (K2 ^ 3 * (ε_c * ((K_kh * K_pin1) *
          arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i))) +
        C_bd * ((K_kh * ENNReal.ofReal (s / (1 - ρ)) ^ p * K_pin0) *
          arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i))))))) := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact add_le_add (mul_le_mul_of_nonneg_left hstepD1 zero_le)
          (mul_le_mul_of_nonneg_left hstepD2 zero_le)
    _ = (M_1 * ε_c + M_2 * ENNReal.ofReal (s / (1 - ρ)) ^ p) *
        arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i)) := by
        dsimp only [M_1, M_2]; ring
  }
  refine (iSup_le fun j => ?_).trans ((add_le_add hM1_bd hM2_bd).trans ((ENNReal.add_halves ε).le.trans hε_le))
  unfold oneCoordinateTestPowerConstant
  exact iInf_le (fun c : {M : ℝ≥0∞ // DiscWindowTestBound μ ν (fun w => w j) j.removeNth
      (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P) p s M} => c.val)
    ⟨M_1 * ε_c + M_2 * ENNReal.ofReal (s / (1 - ρ)) ^ p, hbound_j j⟩

end
end PolydiscLean
