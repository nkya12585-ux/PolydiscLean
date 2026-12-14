import PolydiscLean.PolydiscWindowPeaks

open MeasureTheory Filter Finset Metric Set
open scoped ENNReal Topology ComplexConjugate
namespace PolydiscLean
noncomputable section

def geomApprox (a : ℂ) (M : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range M, Polynomial.C (a ^ k) * Polynomial.X ^ k

theorem geomApprox_eval (a z : ℂ) (M : ℕ) :
    (geomApprox a M).eval z = ∑ k ∈ Finset.range M, (a * z) ^ k := by
  unfold geomApprox
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [mul_pow]

theorem complex_pow_sub_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (L : ℕ) :
    ‖x ^ L - y ^ L‖ ≤ (L : ℝ) * ‖x - y‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hid : x ^ (L + 1) - y ^ (L + 1) = (x - y) * x ^ L + y * (x ^ L - y ^ L) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖x - y‖ * ‖x‖ ^ L ≤ ‖x - y‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    have h2 : ‖y‖ * ‖x ^ L - y ^ L‖ ≤ (L : ℝ) * ‖x - y‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hy).trans ih
    push_cast
    linarith

def windowPeakPoly (t : ℝ) (ξ : ℂ) (L M : ℕ) : Polynomial ℂ :=
  (Polynomial.C (t : ℂ) * geomApprox (conj (windowNode t ξ)) M) ^ L

theorem windowPeak_poly_approx {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (L M : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖windowPeak t ξ z L - (windowPeakPoly t ξ L M).eval z‖ ≤ (L : ℝ) * (1 - t) ^ M := by
  let a := conj (windowNode t ξ)
  have ha : ‖a‖ = 1 - t := by
    simp only [a, RCLike.norm_conj]
    exact node_norm ht1 hξ
  have haz : ‖a * z‖ ≤ 1 - t := by
    rw [norm_mul, ha]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht1) hz
  let x : ℂ := (t : ℂ) / windowDenom t ξ z
  let y : ℂ := (t : ℂ) * (geomApprox a M).eval z
  have hx_pow : x ^ L = windowPeak t ξ z L := rfl
  have hy_pow : y ^ L = (windowPeakPoly t ξ L M).eval z := by
    simp [windowPeakPoly, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, y, a]
  rw [← hx_pow, ← hy_pow]
  have hden_lo : t ≤ ‖windowDenom t ξ z‖ := window_denom_lower ht ht1 hξ hz
  have hx1 : ‖x‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact (div_le_one (ht.trans_le hden_lo)).mpr hden_lo
  have hgeom_real : t * ∑ k ∈ Finset.range M, (1 - t) ^ k ≤ 1 := by
    have hmul : (1 - t - 1) * ∑ k ∈ Finset.range M, (1 - t) ^ k = (1 - t) ^ M - 1 :=
      mul_geom_sum (1 - t) M
    have hnonneg : 0 ≤ (1 - t) ^ M := pow_nonneg (sub_nonneg.mpr ht1) M
    linarith
  have hy1 : ‖y‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, geomApprox_eval]
    calc
      t * ‖∑ k ∈ Finset.range M, (a * z) ^ k‖ ≤
          t * ∑ k ∈ Finset.range M, ‖(a * z) ^ k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht.le
      _ ≤ t * ∑ k ∈ Finset.range M, (1 - t) ^ k := by
        apply mul_le_mul_of_nonneg_left _ ht.le
        apply Finset.sum_le_sum
        intro k _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) haz k
      _ ≤ 1 := hgeom_real
  have hden_ne : windowDenom t ξ z ≠ 0 := norm_pos_iff.mp (ht.trans_le hden_lo)
  have hdiff_id : windowDenom t ξ z * (x - y) = (t : ℂ) * (a * z) ^ M := by
    have hd : windowDenom t ξ z = 1 - a * z := rfl
    have hg : (1 - a * z) * ∑ k ∈ Finset.range M, (a * z) ^ k = 1 - (a * z) ^ M := by
      linear_combination -mul_geom_sum (a * z) M
    simp only [x, y, geomApprox_eval]
    rw [mul_sub, mul_div_cancel₀ _ hden_ne, mul_left_comm (windowDenom t ξ z) (t : ℂ)]
    have hg' : windowDenom t ξ z * ∑ k ∈ Finset.range M, (a * z) ^ k = 1 - (a * z) ^ M := hg
    rw [hg']
    ring
  have hdiff : ‖x - y‖ ≤ (1 - t) ^ M := by
    have hn := congrArg norm hdiff_id
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_pow] at hn
    have hbd : ‖windowDenom t ξ z‖ * ‖x - y‖ ≤ ‖windowDenom t ξ z‖ * (1 - t) ^ M := by
      calc
        ‖windowDenom t ξ z‖ * ‖x - y‖ = t * ‖a * z‖ ^ M := hn
        _ ≤ t * (1 - t) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) haz M) ht.le
        _ ≤ ‖windowDenom t ξ z‖ * (1 - t) ^ M :=
          mul_le_mul_of_nonneg_right hden_lo (pow_nonneg (sub_nonneg.mpr ht1) M)
    exact le_of_mul_le_mul_left hbd (ht.trans_le hden_lo)
  exact (complex_pow_sub_le hx1 hy1 L).trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg L))

def polynomialWindowPeakMv {d : ℕ} (j : Fin (d + 1)) (a t : ℝ) (L M : ℕ)
    (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  (windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval₂ MvPolynomial.C (MvPolynomial.X j) *
    MvPolynomial.rename j.succAbove P

theorem polynomialWindowPeakMv_eval {d : ℕ} (j : Fin (d + 1)) (a t : ℝ) (L M : ℕ)
    (P : MvPolynomial (Fin d) ℂ) (w : Fin (d + 1) → ℂ) :
    MvPolynomial.eval w (polynomialWindowPeakMv j a t L M P) =
      (windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval (w j) *
        MvPolynomial.eval (j.removeNth w) P := by
  unfold polynomialWindowPeakMv
  rw [map_mul, MvPolynomial.eval_rename]
  congr 1
  · change (MvPolynomial.eval w)
      ((windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval₂ MvPolynomial.C (MvPolynomial.X j)) = _
    simp only [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum,
      map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem polynomialWindowPeak_uniform_mvPoly {d : ℕ} (j : Fin (d + 1)) {a t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (L : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : MvPolynomial (Fin (d + 1)) ℂ, ∀ w ∈ closedPolydisc (d + 1),
      ‖polynomialWindowPeak j a t L P w - MvPolynomial.eval w Q‖ ≤ ε := by
  intro ε hε
  have hcompact : IsCompact (closedPolydisc d) := by
    have e : closedPolydisc d = (Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1) := by
      ext v; simp [closedPolydisc, Set.mem_pi, Metric.mem_closedBall]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (differentiable_mvPolynomial_eval P).continuous.continuousOn
  set C₀ : ℝ := max C 1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrem_bd : ∀ w ∈ closedPolydisc (d + 1), ‖MvPolynomial.eval (j.removeNth w) P‖ ≤ C₀ := by
    intro w hw
    exact (hC _ (fun i => hw (j.succAbove i))).trans (le_max_left _ _)
  have hlt1 : 1 - t < 1 := sub_lt_self 1 ht
  have hnn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlim : Tendsto (fun M : ℕ => (L : ℝ) * C₀ * (1 - t) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨polynomialWindowPeakMv j a t L M P, fun w hw => ?_⟩
  rw [polynomialWindowPeakMv_eval]
  have hfac : polynomialWindowPeak j a t L P w -
      (windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval (w j) *
        MvPolynomial.eval (j.removeNth w) P =
      (windowPeak t (boundaryPoint (a : Circle1)) (w j) L -
        (windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval (w j)) *
        MvPolynomial.eval (j.removeNth w) P := by
    unfold polynomialWindowPeak; ring
  rw [hfac, norm_mul]
  have hp1 := windowPeak_poly_approx ht ht1
    (ξ := boundaryPoint (a : Circle1)) (Circle.norm_coe _) L M (z := w j) (hw j)
  have hp2 := hrem_bd w hw
  calc
    ‖windowPeak t (boundaryPoint (a : Circle1)) (w j) L -
        (windowPeakPoly t (boundaryPoint (a : Circle1)) L M).eval (w j)‖ *
        ‖MvPolynomial.eval (j.removeNth w) P‖
      ≤ ((L : ℝ) * (1 - t) ^ M) * C₀ :=
        mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
    _ = (L : ℝ) * C₀ * (1 - t) ^ M := by ring
    _ ≤ ε := (hM M le_rfl).le

theorem polyHardy_mono {m : ℕ} {p : ℝ} (hp : 0 < p) {f g : (Fin m → ℂ) → ℂ}
    (h : ∀ z ∈ polydisc m, ‖f z‖ ≤ ‖g z‖) :
    polyHardy p f ≤ polyHardy p g := by
  apply iSup_mono
  intro r
  apply lintegral_mono
  intro u
  exact ENNReal.rpow_le_rpow
    (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h _ (ray_radius_mem u r)))
    hp.le

theorem polyHardy_const_le {m : ℕ} {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε)
    {f : (Fin m → ℂ) → ℂ} (hf : ∀ z ∈ polydisc m, ‖f z‖ ≤ ε) :
    polyHardy p f ≤ ENNReal.ofReal ε ^ p := by
  apply iSup_le
  intro r
  calc
    (∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m)
      ≤ ∫⁻ _ : Torus m, ENNReal.ofReal ε ^ p ∂torusMeasure m :=
        lintegral_mono fun u => ENNReal.rpow_le_rpow
          (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf _ (ray_radius_mem u r))) hp.le
    _ = ENNReal.ofReal ε ^ p := by simp

theorem continuous_ray_radius {m : ℕ} (r : Radius) :
    Continuous (fun u : Torus m => ray u r.val) := by
  apply continuous_pi
  intro j
  exact continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))

theorem polyHardy_triangle_le_one {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {f g : (Fin m → ℂ) → ℂ} (hf : ContinuousOn f (polydisc m))
    (hg : ContinuousOn g (polydisc m)) :
    polyHardy p (f + g) ≤ polyHardy p f + polyHardy p g := by
  apply iSup_le
  intro r
  have hmf : Measurable (fun u => ‖f (ray u r.val)‖ₑ ^ p) :=
    ((hf.comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm).pow_const p
  have hmg : Measurable (fun u => ‖g (ray u r.val)‖ₑ ^ p) :=
    ((hg.comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm).pow_const p
  calc
    (∫⁻ u, ‖(f + g) (ray u r.val)‖ₑ ^ p ∂torusMeasure m)
      ≤ ∫⁻ u, (‖f (ray u r.val)‖ₑ ^ p + ‖g (ray u r.val)‖ₑ ^ p) ∂torusMeasure m := by
        apply lintegral_mono
        intro u
        refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp.le).trans ?_
        exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1
    _ = (∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) +
        (∫⁻ u, ‖g (ray u r.val)‖ₑ ^ p ∂torusMeasure m) :=
      lintegral_add_left hmf _
    _ ≤ polyHardy p f + polyHardy p g :=
      add_le_add (le_iSup (fun r : Radius => ∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) r)
        (le_iSup (fun r : Radius => ∫⁻ u, ‖g (ray u r.val)‖ₑ ^ p ∂torusMeasure m) r)

theorem polyHardy_triangle_ge_one {m : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {f g : (Fin m → ℂ) → ℂ} (hf : ContinuousOn f (polydisc m))
    (hg : ContinuousOn g (polydisc m)) :
    polyHardy p (f + g) ^ (1 / p) ≤ polyHardy p f ^ (1 / p) + polyHardy p g ^ (1 / p) := by
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hsup : polyHardy p (f + g) ^ (1 / p) =
      ⨆ r : Radius, (∫⁻ u, ‖(f + g) (ray u r.val)‖ₑ ^ p ∂torusMeasure m) ^ (1 / p) :=
    ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hp) _
  rw [hsup]
  apply iSup_le
  intro r
  have hmf : AEMeasurable (fun u => ‖f (ray u r.val)‖ₑ) (torusMeasure m) :=
    (hf.comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm.aemeasurable
  have hmg : AEMeasurable (fun u => ‖g (ray u r.val)‖ₑ) (torusMeasure m) :=
    (hg.comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm.aemeasurable
  have hle : (∫⁻ u, ‖(f + g) (ray u r.val)‖ₑ ^ p ∂torusMeasure m) ^ (1 / p) ≤
      (∫⁻ u, (‖f (ray u r.val)‖ₑ + ‖g (ray u r.val)‖ₑ) ^ p ∂torusMeasure m) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun u => ENNReal.rpow_le_rpow (enorm_add_le _ _) hp.le) (by positivity)
  refine hle.trans ((ENNReal.lintegral_Lp_add_le hmf hmg hp1).trans ?_)
  exact add_le_add
    (ENNReal.rpow_le_rpow (le_iSup (fun r : Radius => ∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) r) (by positivity))
    (ENNReal.rpow_le_rpow (le_iSup (fun r : Radius => ∫⁻ u, ‖g (ray u r.val)‖ₑ ^ p ∂torusMeasure m) r) (by positivity))

theorem polyHardy_comp_le_of_uniform_mvPoly {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)} (hΦ : Set.MapsTo Φ (polydisc m) (polydisc d))
    (hcΦ : ContinuousOn Φ (polydisc m)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q))
    {f : (Fin d → ℂ) → ℂ} (hcf : ContinuousOn f (polydisc d))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ polydisc d,
      ‖f w - MvPolynomial.eval w Q‖ ≤ ε) :
    polyHardy p (f ∘ Φ) ≤ C * polyHardy p f := by
  have hc_sub (Q : MvPolynomial (Fin d) ℂ) :
      ContinuousOn (fun w => f w - MvPolynomial.eval w Q) (polydisc d) :=
    hcf.sub (differentiable_mvPolynomial_eval Q).continuous.continuousOn
  have hc_q (Q : MvPolynomial (Fin d) ℂ) :
      ContinuousOn (fun w => MvPolynomial.eval w Q) (polydisc d) :=
    (differentiable_mvPolynomial_eval Q).continuous.continuousOn
  have hc_fΦ : ContinuousOn (f ∘ Φ) (polydisc m) := hcf.comp hcΦ hΦ
  have hc_qΦ (Q : MvPolynomial (Fin d) ℂ) :
      ContinuousOn (fun z => MvPolynomial.eval (Φ z) Q) (polydisc m) :=
    (hc_q Q).comp hcΦ hΦ
  by_cases hp1 : p ≤ 1
  · apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ htop
    set C0 : ℝ := C.toReal + 1
    have hC0 : 0 < C0 := by positivity
    have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    set ε : ℝ := ((δ : ℝ) / C0) ^ (1 / p)
    have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hδr hC0) _
    obtain ⟨Q, hQ⟩ := happrox ε hε
    have h1 : polyHardy p (f ∘ Φ) ≤
        polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) +
          polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) := by
      have hid : f ∘ Φ = (fun z => MvPolynomial.eval (Φ z) Q) +
          (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) := by
        ext z; simp
      rw [hid]
      exact polyHardy_triangle_le_one hp hp1 (hc_qΦ Q) ((hc_sub Q).comp hcΦ hΦ)
    have h2 : polyHardy p (fun w => MvPolynomial.eval w Q) ≤
        polyHardy p f + polyHardy p (fun w => f w - MvPolynomial.eval w Q) := by
      have hid : (fun w => MvPolynomial.eval w Q) = f +
          (fun w => MvPolynomial.eval w Q - f w) := by
        ext w; simp
      rw [hid]
      have htri := polyHardy_triangle_le_one hp hp1 hcf ((hc_q Q).sub hcf)
      have heq : ((fun w => MvPolynomial.eval w Q) - f) =
          fun w => MvPolynomial.eval w Q - f w := rfl
      have hneg : polyHardy p (fun w => MvPolynomial.eval w Q - f w) =
          polyHardy p (fun w => f w - MvPolynomial.eval w Q) := by
        apply iSup_congr; intro r; apply lintegral_congr; intro u
        rw [← eNorm_neg]; simp
      rwa [heq, hneg] at htri
    have h3 : polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) ≤ ENNReal.ofReal ε ^ p :=
      polyHardy_const_le hp hε.le fun z hz => hQ (Φ z) (hΦ hz)
    have h4 : polyHardy p (fun w => f w - MvPolynomial.eval w Q) ≤ ENNReal.ofReal ε ^ p :=
      polyHardy_const_le hp hε.le fun w hw => hQ w hw
    have hrpow : ENNReal.ofReal ε ^ p = ENNReal.ofReal (ε ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg hε.le hp.le
    have hεp : (C + 1) * ENNReal.ofReal ε ^ p ≤ (δ : ℝ≥0∞) := by
      have heqpow : ε ^ p = (δ : ℝ) / C0 := by
        dsimp only [ε]
        rw [← Real.rpow_mul (div_pos hδr hC0).le, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hrpow, heqpow, ← ENNReal.ofReal_coe_nnreal]
      have hC_eq : C + 1 = ENNReal.ofReal C0 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_toReal hC, ENNReal.ofReal_one]
      rw [hC_eq, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel₀ _ hC0.ne'])
    calc
      polyHardy p (f ∘ Φ)
        ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q) + ENNReal.ofReal ε ^ p :=
          h1.trans (add_le_add (hpoly Q) h3)
      _ ≤ C * (polyHardy p f + ENNReal.ofReal ε ^ p) + ENNReal.ofReal ε ^ p :=
          add_le_add (mul_le_mul' le_rfl (h2.trans (add_le_add le_rfl h4))) le_rfl
      _ = C * polyHardy p f + (C + 1) * ENNReal.ofReal ε ^ p := by ring
      _ ≤ C * polyHardy p f + (δ : ℝ≥0∞) := add_le_add le_rfl hεp
  · have hp1' : 1 ≤ p := le_of_not_ge hp1
    apply (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp)).mp
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ htop
    set C0 : ℝ := (C ^ (1 / p)).toReal + 1
    have hC_top : C ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hC
    have hC0 : 0 < C0 := by positivity
    have hδr : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    set ε : ℝ := (δ : ℝ) / C0
    have hε : 0 < ε := div_pos hδr hC0
    obtain ⟨Q, hQ⟩ := happrox ε hε
    have h1 : polyHardy p (f ∘ Φ) ^ (1 / p) ≤
        polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ^ (1 / p) +
          polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) ^ (1 / p) := by
      have hid : f ∘ Φ = (fun z => MvPolynomial.eval (Φ z) Q) +
          (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) := by
        ext z; simp
      rw [hid]
      exact polyHardy_triangle_ge_one hp1' (hc_qΦ Q) ((hc_sub Q).comp hcΦ hΦ)
    have h2 : polyHardy p (fun w => MvPolynomial.eval w Q) ^ (1 / p) ≤
        polyHardy p f ^ (1 / p) +
          polyHardy p (fun w => f w - MvPolynomial.eval w Q) ^ (1 / p) := by
      have hid : (fun w => MvPolynomial.eval w Q) = f +
          (fun w => MvPolynomial.eval w Q - f w) := by
        ext w; simp
      rw [hid]
      have htri := polyHardy_triangle_ge_one hp1' hcf ((hc_q Q).sub hcf)
      have heq : ((fun w => MvPolynomial.eval w Q) - f) =
          fun w => MvPolynomial.eval w Q - f w := rfl
      have hneg : polyHardy p (fun w => MvPolynomial.eval w Q - f w) =
          polyHardy p (fun w => f w - MvPolynomial.eval w Q) := by
        apply iSup_congr; intro r; apply lintegral_congr; intro u
        rw [← eNorm_neg]; simp
      rwa [heq, hneg] at htri
    have h3 : polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) Q) ^ (1 / p) ≤
        ENNReal.ofReal ε := by
      refine (ENNReal.rpow_le_rpow (polyHardy_const_le hp hε.le fun z hz => hQ (Φ z) (hΦ hz))
        (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have h4 : polyHardy p (fun w => f w - MvPolynomial.eval w Q) ^ (1 / p) ≤
        ENNReal.ofReal ε := by
      refine (ENNReal.rpow_le_rpow (polyHardy_const_le hp hε.le fun w hw => hQ w hw)
        (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have hpoly_q : polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ^ (1 / p) ≤
        C ^ (1 / p) * polyHardy p (fun w => MvPolynomial.eval w Q) ^ (1 / p) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact ENNReal.rpow_le_rpow (hpoly Q) (by positivity)
    have hεp : (C ^ (1 / p) + 1) * ENNReal.ofReal ε ≤ (δ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      have hC_eq : C ^ (1 / p) + 1 = ENNReal.ofReal C0 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_toReal hC_top, ENNReal.ofReal_one]
      rw [hC_eq, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel₀ _ hC0.ne'])
    calc
      polyHardy p (f ∘ Φ) ^ (1 / p)
        ≤ C ^ (1 / p) * polyHardy p (fun w => MvPolynomial.eval w Q) ^ (1 / p) +
            ENNReal.ofReal ε :=
          h1.trans (add_le_add hpoly_q h3)
      _ ≤ C ^ (1 / p) * (polyHardy p f ^ (1 / p) + ENNReal.ofReal ε) + ENNReal.ofReal ε :=
          add_le_add (mul_le_mul' le_rfl (h2.trans (add_le_add le_rfl h4))) le_rfl
      _ = C ^ (1 / p) * polyHardy p f ^ (1 / p) + (C ^ (1 / p) + 1) * ENNReal.ofReal ε := by ring
      _ ≤ C ^ (1 / p) * polyHardy p f ^ (1 / p) + (δ : ℝ≥0∞) := add_le_add le_rfl hεp

theorem uniform_mvPoly_mix {d N : ℕ} (f : Fin N → (Fin d → ℂ) → ℂ)
    (hf : ∀ i ε, 0 < ε → ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖f i w - MvPolynomial.eval w Q‖ ≤ ε) (s : Fin N → Bool) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖mix f s w - MvPolynomial.eval w Q‖ ≤ ε := by
  intro ε hε
  have h1 : ∀ i : Fin N, ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖f i w - MvPolynomial.eval w Q‖ ≤ ε / (N + 1 : ℝ) :=
    fun i => hf i (ε / (N + 1 : ℝ)) (by positivity)
  choose Q hQ using h1
  refine ⟨∑ i : Fin N, if s i then Q i else -Q i, fun w hw => ?_⟩
  have hmix : mix f s w - MvPolynomial.eval w (∑ i : Fin N, if s i then Q i else -Q i) =
      ∑ i : Fin N, (if s i then (f i w - MvPolynomial.eval w (Q i))
        else -(f i w - MvPolynomial.eval w (Q i))) := by
    unfold mix walk signed
    simp only [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp [map_neg] <;> ring
  rw [hmix]
  calc
    ‖∑ i : Fin N, if s i then f i w - MvPolynomial.eval w (Q i)
        else -(f i w - MvPolynomial.eval w (Q i))‖
      ≤ ∑ i : Fin N, ‖if s i then f i w - MvPolynomial.eval w (Q i)
          else -(f i w - MvPolynomial.eval w (Q i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (ε / (N + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      cases s i
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_neg, hQ i w hw]
      · simp only [↓reduceIte, hQ i w hw]
    _ = (N : ℝ) * (ε / (N + 1 : ℝ)) := by simp
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end
end PolydiscLean
