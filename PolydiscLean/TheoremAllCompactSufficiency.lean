import PolydiscLean.CompactMeshEstimates

open MeasureTheory Filter Finset Set Metric
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem locallyNullPolynomials_point {d : ℕ}
    {Q : ℕ → MvPolynomial (Fin d) ℂ} (hQ : LocallyNullPolynomials Q)
    (w : Fin d → ℂ) (hw : w ∈ polydisc d) :
    Tendsto (fun n => MvPolynomial.eval w (Q n)) atTop (𝓝 0) := by
  let ρ := ‖w‖
  have hρ : ρ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hw
  exact (hQ ρ (norm_nonneg w) hρ).tendsto_at (fun j => norm_le_pi_norm w j)

theorem tendsto_enorm_rpow_zero {f : ℕ → ℂ} {p : ℝ} (hp : 0 < p)
    (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => ‖f n‖ₑ ^ p) atTop (𝓝 0) := by
  let g := fun z : ℂ => ‖z‖ₑ ^ p
  have hc : Continuous g := ENNReal.continuous_rpow_const.comp continuous_eNorm
  have h' := (hc.tendsto 0).comp h
  change Tendsto (fun n => g (f n)) atTop (𝓝 (g 0)) at h'
  simpa only [g, eNorm_zero, ENNReal.zero_rpow_of_pos hp] using h'

theorem compactness_null_assemble {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0))
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) (hQ : LocallyNullPolynomials Q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hQb : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B)
    (hrem : ∀ j : Fin (d + 1), ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      (∀ P : MvPolynomial (Fin d) ℂ,
        polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) P) ≤
          C * polyHardy p (fun w => MvPolynomial.eval w P)) ∧
      (∀ P : ℕ → MvPolynomial (Fin d) ℂ, LocallyNullPolynomials P →
        (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ B) →
        Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) (P n)))
          atTop (𝓝 0))) :
    Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q n))) atTop (𝓝 0) := by
  classical
  let c : ℝ := 8 * (Real.pi + 1)
  let F := fun n z => MvPolynomial.eval (Φ z) (Q n)
  have h₀ : Tendsto (fun n => ‖F n 0‖ₑ ^ p) atTop (𝓝 0) :=
    tendsto_enorm_rpow_zero hp (locallyNullPolynomials_point hQ (Φ 0)
      (hΦ (show (0 : Fin m → ℂ) ∈ polydisc m from fun j => by simp)))
  have hlimj (j : Fin (d + 1)) :
      Tendsto (fun n => ∫⁻ y, partialConePower Φ j (Q n) p Set.univ y ∂coneProduct m)
        atTop (𝓝 0) := by
    obtain ⟨C, hC, hb, hn⟩ := hrem j
    exact compactness_partialConePower_tendsto_zero hp hd hΦ hσ ht hlim j hC hb hn Q hQ hB hQb
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hlimj j)
  simp only [Finset.sum_const_zero] at hsum
  let K := ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2)
  have hK : K ≠ ∞ := by unfold K; finiteness
  have harea : Tendsto (fun n => slicedArea p c (F n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr hK))
      (fun _ => zero_le) (fun n => slicedArea_compPartialDerivative_bound hd hp (Q n))
  obtain ⟨C,hC,H⟩ := eq_area hp (show 7 ≤ c by dsimp [c]; linarith [Real.pi_pos])
  have hlim' := ENNReal.Tendsto.const_mul (h₀.add harea) (Or.inr hC)
  simp only [zero_add, mul_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => zero_le) (fun n => (H m (F n)
      ((differentiable_mvPolynomial_eval (Q n)).comp_differentiableOn hd)).1)

theorem compactness_null_of_lim_zero : ∀ (d m : ℕ) {p : ℝ} (_hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (_hd : DifferentiableOn ℂ Φ (polydisc m))
    (_hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (_hσ : Tendsto σ atTop atTop)
    (_ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (_hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0))
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) (_hQ : LocallyNullPolynomials Q)
    {B : ℝ≥0∞} (_hB : B ≠ ∞) (_hQb : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B),
    Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q n))) atTop (𝓝 0) := by
  intro d
  induction d with
  | zero =>
    intro m p hp Φ hd hΦ W σ hσ ht hlim Q hQ B hB hQb
    apply compactness_null_assemble hp hd hΦ hσ ht hlim Q hQ hB hQb
    intro j
    letI : Nonempty Radius := ⟨radii 0⟩
    refine ⟨1, ENNReal.one_ne_top, ?_, ?_⟩
    · intro P
      have hz (z : Fin m → ℂ) : j.removeNth (Φ z) = 0 := Subsingleton.elim _ _
      simp only [hz]
      have h (k : ℕ) (f : Fin 0 → ℂ) :
          polyHardy p (fun _ : Fin k → ℂ => MvPolynomial.eval f P) =
            ‖MvPolynomial.eval f P‖ₑ ^ p := by
        unfold polyHardy
        simp only [lintegral_const, measure_univ, mul_one, iSup_const]
      have he : (fun w : Fin 0 → ℂ => MvPolynomial.eval w P) =
          fun _ => MvPolynomial.eval 0 P := funext fun w => by rw [Subsingleton.elim w 0]
      rw [he, h, h, one_mul]
    · intro P hP _
      have ht0 := locallyNullPolynomials_point hP (0 : Fin 0 → ℂ) (fun k => k.elim0)
      have h (n : ℕ) :
          polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) (P n)) =
            ‖MvPolynomial.eval (0 : Fin 0 → ℂ) (P n)‖ₑ ^ p := by
        unfold polyHardy
        simp only [show ∀ w : Fin 0 → ℂ, w = 0 from fun w => Subsingleton.elim _ _,
          lintegral_const, measure_univ, mul_one, iSup_const]
      simp only [h]
      exact tendsto_enorm_rpow_zero hp ht0
  | succ d ih =>
    intro m p hp Φ hd hΦ W σ hσ ht hlim Q hQ B hB hQb
    apply compactness_null_assemble hp hd hΦ hσ ht hlim Q hQ hB hQb
    intro j
    have hproj : Differentiable ℂ (j.removeNth : (Fin (d + 2) → ℂ) → Fin (d + 1) → ℂ) :=
      differentiable_pi.mpr fun k => differentiable_apply (j.succAbove k)
    have hdr := hproj.comp_differentiableOn hd
    have hrmap : MapsTo (j.removeNth ∘ Φ) (polydisc m) (polydisc (d + 1)) :=
      fun _ hz k => hΦ hz (j.succAbove k)
    have htr : ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => j.removeNth (Φ (ray u (radii (σ n)).val))) atTop
          (𝓝 (j.removeNth (W u))) :=
      ht.mono fun u hu => (hproj.continuous.tendsto (W u)).comp hu
    have hr := tendsto_lim_zero_removeNth hp hd hΦ ht hlim j
    obtain ⟨_, hμr, _⟩ := pushforward_for_holomorphic_tests hdr hrmap hσ htr
    have hAr := A1_of_lim_finite d m hp hdr hrmap hσ htr hμr
      (finite_test_scale_of_tendsto_zero _ p hr)
    obtain ⟨C, hC, H⟩ := boundedness_of_A1 hp hdr hrmap hσ htr hμr hAr
    exact ⟨C, hC, H, fun P hP ⟨B', hB', hPb⟩ =>
      ih m hp hdr hrmap hσ htr hr P hP hB' hPb⟩

theorem polyHardy_subsequence_locallyCauchy {d : ℕ} {p : ℝ} (hp : 0 < p)
    (Q : ℕ → MvPolynomial (Fin d) ℂ) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hQ : ∀ n, polyHardy p (fun z => MvPolynomial.eval z (Q n)) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b → ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ ρ) →
        ‖MvPolynomial.eval z (Q (φ a)) - MvPolynomial.eval z (Q (φ b))‖ < ε := by
  classical
  have H (k : ℕ) (f : ℕ → ℕ) :=
    polyHardy_arzela_dilation hp (radii k).property.1.le (radii k).property.2
      (Q ∘ f) hB (fun n => hQ (f n))
  choose ψ g hψ hg hconv using H
  let s : ℕ → ℕ → ℕ := Nat.rec id (fun k f => f ∘ ψ k f)
  have hs (k : ℕ) : StrictMono (s k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hψ k (s k))
  let φ : ℕ → ℕ := fun n => s n n
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change s n n < s n (ψ n (s n) (n + 1))
    exact hs n (lt_of_lt_of_le (Nat.lt_succ_self n) ((hψ n (s n)).id_le _))
  have hf {k l : ℕ} (hkl : k ≤ l) : ∃ ι : ℕ → ℕ, StrictMono ι ∧ s l = s k ∘ ι := by
    induction hkl with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step l _ ih =>
      obtain ⟨ι, hι, he⟩ := ih
      exact ⟨ι ∘ ψ l (s l), hι.comp (hψ l (s l)), congrArg (fun f => f ∘ ψ l (s l))
        he⟩
  refine ⟨φ, hφ, fun ρ hρ0 hρ1 ε hε => ?_⟩
  have hr : ∃ k : ℕ, ρ ≤ (radii k).val := by
    obtain ⟨k, hk⟩ := radii_cofinal (⟨max ρ (1/2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt hρ1 (by norm_num)⟩ : Radius)
    exact ⟨k, (le_max_left _ _).trans hk⟩
  obtain ⟨k, hk⟩ := hr
  have ht := Metric.tendstoUniformlyOn_iff.mp (hconv k (s k)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨max N (k + 1), fun a b ha hb z hz => ?_⟩
  have hpt (n : ℕ) (hn : max N (k + 1) ≤ n) :
      ∃ l, N ≤ l ∧ φ n = s (k + 1) l := by
    obtain ⟨ι, hι, h⟩ := hf ((le_max_right _ _).trans hn)
    exact ⟨ι n, ((le_max_left _ _).trans hn).trans (hι.id_le _), congrFun h n⟩
  obtain ⟨a', ha', hea⟩ := hpt a ha
  obtain ⟨b', hb', heb⟩ := hpt b hb
  let r := (radii k).val
  let w : Fin d → ℂ := fun j => z j / (r : ℂ)
  have hr0 : 0 < r := (radii k).property.1
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hw : w ∈ closedPolydisc d := by
    intro j
    change ‖z j / (r : ℂ)‖ ≤ 1
    rw [norm_div, hnorm, div_le_one hr0]
    exact (hz j).trans hk
  have he : (r : ℂ) • w = z := by
    funext j
    change (r : ℂ) * (z j / (r : ℂ)) = z j
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp
  have haU := hN a' ha' w hw
  have hbU := hN b' hb' w hw
  change dist (g k (s k) w) (MvPolynomial.eval ((r : ℂ) • w) (Q (s (k + 1) a'))) < ε / 2 at haU
  change dist (g k (s k) w) (MvPolynomial.eval ((r : ℂ) • w) (Q (s (k + 1) b'))) < ε / 2 at hbU
  rw [he, ← hea] at haU
  rw [he, ← heb] at hbU
  rw [← dist_eq_norm]
  exact (dist_triangle _ (g k (s k) w) _).trans_lt
    ((add_lt_add (by rwa [dist_comm]) hbU).trans_eq (by ring))

theorem polyHardy_sub_le {m : ℕ} {p : ℝ} (hp : 0 < p)
    {f g : (Fin m → ℂ) → ℂ} (hf : ContinuousOn f (polydisc m)) :
    polyHardy p (fun z => f z - g z) ≤
      (2 : ℝ≥0∞) ^ p * (polyHardy p f + polyHardy p g) := by
  apply iSup_le
  intro r
  have hfin : (2 : ℝ≥0∞) ^ p ≠ ∞ := by finiteness
  have hmf : Measurable (fun u => ‖f (ray u r.val)‖ₑ ^ p) :=
    (hf.comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm.pow_const _
  calc
    _ ≤ ∫⁻ u, (2 : ℝ≥0∞) ^ p * (‖f (ray u r.val)‖ₑ ^ p + ‖g (ray u r.val)‖ₑ ^ p)
        ∂torusMeasure m := lintegral_mono fun u =>
          (ENNReal.rpow_le_rpow
            (show ‖f (ray u r.val) - g (ray u r.val)‖ₑ ≤
              ‖f (ray u r.val)‖ₑ + ‖g (ray u r.val)‖ₑ from eNorm_sub_le) hp.le).trans
            (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ hfin, lintegral_add_left hmf _]
      exact mul_le_mul' le_rfl (add_le_add
        (le_iSup (fun s : Radius => ∫⁻ u, ‖f (ray u s.val)‖ₑ ^ p ∂torusMeasure m) r)
        (le_iSup (fun s : Radius => ∫⁻ u, ‖g (ray u s.val)‖ₑ ^ p ∂torusMeasure m) r))

theorem compactness_of_lim_zero_of_bounded {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0)) (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hQ : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : (Fin m → ℂ) → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ g (polydisc m) ∧ polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q (φ n)) - g z))
        atTop (𝓝 0) := by
  classical
  obtain ⟨φ, hφ, hloc⟩ := polyHardy_subsequence_locallyCauchy hp Q hB hQ
  let f := fun n z => MvPolynomial.eval (Φ z) (Q (φ n))
  have hdf (n : ℕ) : DifferentiableOn ℂ (f n) (polydisc m) :=
    (differentiable_mvPolynomial_eval (Q (φ n))).comp_differentiableOn hd
  obtain ⟨_, hμ, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hA := A1_of_lim_finite d m hp hd hΦ hσ ht hμ (finite_test_scale_of_tendsto_zero _ p hlim)
  obtain ⟨C, hC, H⟩ := boundedness_of_A1 hp hd hΦ hσ ht hμ hA
  have hfin (n : ℕ) : polyHardy p (f n) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hB) ((H (Q (φ n))).trans (mul_le_mul' le_rfl (hQ (φ n))))
  have hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      polyHardy p (fun z => f a z - f b z) ≤ ε := by
    intro ε hε
    by_contra hn
    push Not at hn
    choose a b ha hb he using hn
    let P := fun n => Q (φ (a n)) - Q (φ (b n))
    have hlocP : LocallyNullPolynomials P := by
      intro ρ hρ0 hρ1
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := hloc ρ hρ0 hρ1 δ hδ
      refine eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
      rw [dist_comm, dist_zero_right, show MvPolynomial.eval z (P n) =
        MvPolynomial.eval z (Q (φ (a n))) - MvPolynomial.eval z (Q (φ (b n))) from map_sub _ _ _]
      exact hN (a n) (b n) (hn.trans (ha n)) (hn.trans (hb n)) z hz
    have hpB : (2 : ℝ≥0∞) ^ p * (B + B) ≠ ∞ := by finiteness
    have hPb (n : ℕ) :
        polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ (2 : ℝ≥0∞) ^ p * (B + B) := by
      simp only [P, map_sub]
      have hcont : ContinuousOn (fun w => MvPolynomial.eval w (Q (φ (a n)))) (polydisc (d + 1)) :=
        (differentiable_mvPolynomial_eval (Q (φ (a n)))).continuous.continuousOn
      refine (polyHardy_sub_le hp (g := fun w => MvPolynomial.eval w (Q (φ (b n)))) hcont).trans ?_
      exact mul_le_mul' le_rfl (add_le_add (hQ (φ (a n))) (hQ (φ (b n))))
    have hp0 := compactness_null_of_lim_zero d m hp hd hΦ hσ ht hlim P hlocP hpB hPb
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hp0 ε hε)
    exact (not_lt_of_ge (by simpa only [P, f, map_sub] using hN N le_rfl)) (he N)
  obtain ⟨g, hdg, hgf, hgt⟩ := polyHardy_complete hp f hdf hfin hc
  exact ⟨φ, g, hφ, hdg, hgf, hgt⟩

theorem compactness_of_lim_zero {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0)) : PolyCompact m d p Φ := by
  intro Q hQ
  exact compactness_of_lim_zero_of_bounded hp hd hΦ hσ ht hlim Q ENNReal.one_ne_top hQ

end

end PolydiscLean
