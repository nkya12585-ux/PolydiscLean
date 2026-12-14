import PolydiscLean.PolydiscWindowTest
import PolydiscLean.HardyRandomization
import PolydiscLean.FamilySeparation

open MeasureTheory Filter Finset Metric
open scoped ENNReal Topology ComplexConjugate
namespace PolydiscLean

theorem vector_hardy_pushforward_comparable {m d : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (G : ι → (Fin d → ℂ) → ℂ) (hc : ∀ i, Continuous (G i))
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc d)) :
    let μ := (torusMeasure m).map W
    let K := khLow p * khHigh ⌈p/2⌉₊
    vectorPower μ p (fun w i => G i w) ≤ K * vectorHardy p (fun i => G i ∘ Φ) ∧
    vectorHardy p (fun i => G i ∘ Φ) ≤ K * vectorPower μ p (fun w i => G i w) := by
  dsimp only
  let μ := (torusMeasure m).map W
  let A := vectorPower μ p (fun w i => G i w)
  let B := vectorHardy p (fun i => G i ∘ Φ)
  let N : ℝ≥0∞ := Fintype.card (ι → Bool)
  have hn : p / 2 ≤ (⌈p/2⌉₊ : ℝ) := Nat.le_ceil _
  have hnz : N ≠ 0 := by unfold N; positivity
  have hfin : N ≠ ∞ := by unfold N; finiteness
  have hm (s : ι → Bool) : Continuous (mix G s) := by
    unfold mix walk signed
    apply continuous_finsetSum
    intro i _
    split
    · exact hc i
    · exact (hc i).neg
  obtain ⟨_, _, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have he (s : ι → Bool) :
      polyHardy p (mix (fun i => G i ∘ Φ) s) = signPower μ p (fun w i => G i w) s :=
    hpush p hp (mix G s) (hm s) (mix_diff hg s)
  have hA := kh_integral μ p hp _ hn (fun w i => G i w)
    (fun s => ((hm s).measurable.eNorm.pow_const p).aemeasurable)
  have hB := hardy_kh hp _ hn (G := fun i => G i ∘ Φ) (fun i => (hg i).comp hd hΦ)
  simp only [he] at hB
  have hab : N * A ≤ N * (khLow p * khHigh ⌈p/2⌉₊ * B) := by
    calc
      _ ≤ khLow p * ∑ s, signPower μ p (fun w i => G i w) s := hA.1
      _ ≤ khLow p * (khHigh ⌈p/2⌉₊ * N * B) := mul_le_mul' le_rfl hB.2
      _ = _ := by ac_rfl
  have hba : N * B ≤ N * (khLow p * khHigh ⌈p/2⌉₊ * A) := by
    calc
      _ ≤ khLow p * ∑ s, signPower μ p (fun w i => G i w) s := hB.1
      _ ≤ khLow p * (khHigh ⌈p/2⌉₊ * N * A) := mul_le_mul' le_rfl hA.2
      _ = _ := by ac_rfl
  have cancel (x y : ℝ≥0∞) (h : N * x ≤ N * y) : x ≤ y := by
    have q := mul_le_mul' (le_refl N⁻¹) h
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hnz hfin, one_mul, one_mul] at q
  exact ⟨cancel _ _ hab, cancel _ _ hba⟩


noncomputable def closedPolydiscRetract {d : ℕ} (w : Fin d → ℂ) : Fin d → ℂ :=
  fun j => w j / (max 1 ‖w j‖ : ℝ)

theorem continuous_closedPolydiscRetract (d : ℕ) :
    Continuous (closedPolydiscRetract : (Fin d → ℂ) → Fin d → ℂ) := by
  apply continuous_pi
  intro j
  have h : Continuous (fun w : Fin d → ℂ => w j) := continuous_apply j
  have h' : Continuous (fun w : Fin d → ℂ => ((max 1 ‖w j‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.max h.norm)
  exact h.div h' fun w => by
    exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 ‖w j‖)).ne'

theorem closedPolydiscRetract_mem {d : ℕ} (w : Fin d → ℂ) :
    closedPolydiscRetract w ∈ closedPolydisc d := by
  intro j
  change ‖w j / (max 1 ‖w j‖ : ℝ)‖ ≤ 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).mpr (le_max_right _ _)

theorem closedPolydiscRetract_eq {d : ℕ} {w : Fin d → ℂ} (hw : w ∈ closedPolydisc d) :
    closedPolydiscRetract w = w := by
  funext j
  simp [closedPolydiscRetract, max_eq_left (hw j)]


theorem vector_hardy_pushforward_closed_tests {m d : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (G : ι → (Fin d → ℂ) → ℂ) (hc : ∀ i, ContinuousOn (G i) (closedPolydisc d))
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc d)) :
    let μ := (torusMeasure m).map W
    let K := khLow p * khHigh ⌈p/2⌉₊
    vectorPower μ p (fun w i => G i w) ≤ K * vectorHardy p (fun i => G i ∘ Φ) ∧
    vectorHardy p (fun i => G i ∘ Φ) ≤ K * vectorPower μ p (fun w i => G i w) := by
  let G' := fun i => G i ∘ closedPolydiscRetract
  have he (i : ι) {w : Fin d → ℂ} (hw : w ∈ closedPolydisc d) : G' i w = G i w := by
    simp only [G', Function.comp_apply, closedPolydiscRetract_eq hw]
  have hd' (i : ι) : DifferentiableOn ℂ (G' i) (polydisc d) :=
    (hg i).congr fun _ hw => he i (fun j => (hw j).le)
  have hc' (i : ι) : Continuous (G' i) :=
    (hc i).comp_continuous (continuous_closedPolydiscRetract d) closedPolydiscRetract_mem
  have hm : Set.MapsTo Φ (polydisc m) (closedPolydisc d) :=
    fun _ hz j => (hΦ hz j).le
  obtain ⟨_, _, hs⟩ := trace_distribution hd.continuousOn hm ht
  have hμ : vectorPower ((torusMeasure m).map W) p (fun w i => G' i w) =
      vectorPower ((torusMeasure m).map W) p (fun w i => G i w) := by
    unfold vectorPower
    apply lintegral_congr_ae
    filter_upwards [hs] with w hw
    rw [show (fun i => G' i w) = (fun i => G i w) from funext fun i => he i hw]
  have hH : vectorHardy p (fun i => G' i ∘ Φ) = vectorHardy p (fun i => G i ∘ Φ) := by
    unfold vectorHardy
    congr 1
    funext r
    congr 1
    funext u i
    exact he i (hm (ray_radius_mem u r))
  simpa only [hμ, hH] using vector_hardy_pushforward_comparable hp hd hΦ hσ ht G' hc' hd'


noncomputable def polynomialWindowPeak {d : ℕ} (j : Fin (d + 1)) (a t : ℝ) (L : ℕ)
    (P : MvPolynomial (Fin d) ℂ) (w : Fin (d + 1) → ℂ) : ℂ :=
  windowPeak t (boundaryPoint (a : Circle1)) (w j) L *
    MvPolynomial.eval (j.removeNth w) P

theorem polynomialWindowPeak_continuousOn {d : ℕ} (j : Fin (d + 1)) {a t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (L : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    ContinuousOn (polynomialWindowPeak j a t L P) (closedPolydisc (d + 1)) := by
  have ha : ‖boundaryPoint (a : Circle1)‖ = 1 := Circle.norm_coe _
  have hj : Continuous (fun w : Fin (d + 1) → ℂ => w j) := continuous_apply j
  have hrest : Continuous (j.removeNth : (Fin (d + 1) → ℂ) → Fin d → ℂ) :=
    continuous_pi fun i => continuous_apply (j.succAbove i)
  let D := fun w : Fin (d + 1) → ℂ => windowDenom t (boundaryPoint (a : Circle1)) (w j)
  have hD : Continuous D := by
    unfold D windowDenom
    exact continuous_const.sub (continuous_const.mul hj)
  have hn (w : Fin (d + 1) → ℂ) (hw : w ∈ closedPolydisc (d + 1)) : D w ≠ 0 :=
    norm_pos_iff.mp (ht.trans_le (window_denom_lower ht ht1 ha (hw j)))
  have hP := (differentiable_mvPolynomial_eval P).continuous.comp hrest
  have hnum : ContinuousOn (fun _ : Fin (d + 1) → ℂ => (t : ℂ)) (closedPolydisc (d + 1)) :=
    continuousOn_const
  exact ((hnum.div hD.continuousOn hn).pow L).mul hP.continuousOn

theorem polynomialWindowPeak_differentiableOn {d : ℕ} (j : Fin (d + 1)) {a t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (L : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    DifferentiableOn ℂ (polynomialWindowPeak j a t L P) (polydisc (d + 1)) := by
  have ha : ‖boundaryPoint (a : Circle1)‖ = 1 := Circle.norm_coe _
  have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
  have hrest : Differentiable ℂ (j.removeNth : (Fin (d + 1) → ℂ) → Fin d → ℂ) :=
    differentiable_pi.mpr fun i => differentiable_apply (j.succAbove i)
  let D := fun w : Fin (d + 1) → ℂ => windowDenom t (boundaryPoint (a : Circle1)) (w j)
  have hD : Differentiable ℂ D := by
    unfold D windowDenom
    have hconst (c : ℂ) : Differentiable ℂ (fun _ : Fin (d + 1) → ℂ => c) :=
      differentiable_const c
    exact (hconst 1).fun_sub ((hconst (conj (windowNode t (boundaryPoint (a : Circle1))))).fun_mul hj)
  have hn (w : Fin (d + 1) → ℂ) (hw : w ∈ polydisc (d + 1)) : D w ≠ 0 :=
    norm_pos_iff.mp (ht.trans_le (window_denom_lower ht ht1 ha (hw j).le))
  have hP := (differentiable_mvPolynomial_eval P).comp hrest
  have hnum : DifferentiableOn ℂ (fun _ : Fin (d + 1) → ℂ => (t : ℂ)) (polydisc (d + 1)) :=
    differentiableOn_const _
  have hv : DifferentiableOn ℂ (fun w : Fin (d + 1) → ℂ => ((t : ℂ) * (D w)⁻¹) ^ L)
      (polydisc (d + 1)) := (hnum.fun_mul (hD.differentiableOn.inv hn)).pow L
  unfold polynomialWindowPeak windowPeak
  simp only [div_eq_mul_inv]
  exact hv.fun_mul hP.differentiableOn

theorem polynomialWindowPeak_polar {d N : ℕ} (j : Fin (d + 1))
    (a t : Fin N → ℝ) (L : ℕ) (P : Fin N → MvPolynomial (Fin d) ℂ)
    (w : Fin (d + 1) → ℂ) :
    WithLp.toLp 2 (fun i => polynomialWindowPeak j (a i) (t i) L (P i) w) =
      peakVector L a t (discAngle (w j)) ‖w j‖
        (fun i => MvPolynomial.eval (j.removeNth w) (P i)) := by
  simp only [peakVector, disc_polar_reconstruction, polynomialWindowPeak]


theorem vectorPower_euclidean {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] (μ : Measure X) {p : ℝ} (hp : 0 ≤ p)
    (v : X → ι → ℂ) :
    vectorPower μ p v = ∫⁻ x, ‖WithLp.toLp 2 (v x)‖ₑ ^ p ∂μ := by
  unfold vectorPower variance
  apply lintegral_congr
  intro x
  rw [euclidean_enorm_power _ hp]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem polynomialWindowPeak_pullback_bound {m d N : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (j : Fin (d + 1)) (a t : Fin N → ℝ) (L : ℕ)
    (hsize : ∀ i, 0 < t i ∧ t i ≤ 1) (P : Fin N → MvPolynomial (Fin d) ℂ) :
    vectorHardy p (fun i => polynomialWindowPeak j (a i) (t i) L (P i) ∘ Φ) ≤
      khLow p * khHigh ⌈p/2⌉₊ *
        ∫⁻ w, ‖peakVector L a t (discAngle (w j)) ‖w j‖
          (fun i => MvPolynomial.eval (j.removeNth w) (P i))‖ₑ ^ p ∂(torusMeasure m).map W := by
  let G := fun i => polynomialWindowPeak j (a i) (t i) L (P i)
  have hc (i : Fin N) := polynomialWindowPeak_continuousOn j (a := a i)
    (hsize i).1 (hsize i).2 L (P i)
  have hg (i : Fin N) := polynomialWindowPeak_differentiableOn j (a := a i)
    (hsize i).1 (hsize i).2 L (P i)
  have h := (vector_hardy_pushforward_closed_tests hp hd hΦ hσ ht G hc hg).2
  rw [vectorPower_euclidean _ hp.le] at h
  simpa only [G, polynomialWindowPeak_polar] using h


theorem discWindow_chord {a t : ℝ} {w : ℂ} (ht : t ≤ 1)
    (hw : w ∈ discWindow a t) :
    ‖w - boundaryPoint (a : Circle1)‖ ≤ (1 + Real.pi) * t := by
  obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hw
  obtain ⟨y, hy, rfl⟩ := hx
  have h0 : 0 ≤ r := (sub_nonneg.mpr ht).trans hr.1
  change y ∈ Set.Icc (a - min (1*t) 1 / 2) (a + min (1*t) 1 / 2) at hy
  rw [one_mul, min_eq_left ht] at hy
  exact window_chord h0 (by linarith [hr.1]) hr.2
    (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

set_option maxHeartbeats 1000000 in
theorem polynomialWindowPeak_separation {N : ℕ} {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {m d : ℕ}
      {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
      (_hd : DifferentiableOn ℂ Φ (polydisc m))
      (_hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
      (j : Fin (d + 1)) (a t : Fin N → ℝ)
      (_hsize : ∀ i, 0 < t i ∧ t i ≤ 1) (P : Fin N → MvPolynomial (Fin d) ℂ)
      (E : Torus m → Fin N → Set ℂ)
      (_hE : ∀ u i z, z ∈ E u i → Φ (ray u z) j ∈ discWindow (a i) (t i)),
      familyAreaPower (coneProduct m) (fun u => areaMeasure.restrict (cone c u.2)) p
        (fun u i => (E u.1 i).indicator (fun z =>
          deriv (fun w => Φ (ray u.1 w) j) z *
            MvPolynomial.eval (j.removeNth (Φ (ray u.1 z))) (P i) / (t i : ℂ))) ≤
      K * vectorHardy p (fun i => polynomialWindowPeak j (a i) (t i) L (P i) ∘ Φ) := by
  have hC : 0 < 1 + Real.pi := by positivity
  obtain ⟨K, hK, H⟩ := window_separation_hardy (ι := Fin N) hp hc hC L
  refine ⟨K, hK, ?_⟩
  intro m d Φ hd hΦ j a t hsize P E hE
  let ξ := fun i => boundaryPoint (a i : Circle1)
  have hξ (i : Fin N) : ‖ξ i‖ = 1 := Circle.norm_coe _
  let G := fun i => polynomialWindowPeak j (a i) (t i) L (P i) ∘ Φ
  let u := fun (x : Torus m) (z : ℂ) => Φ (ray x z) j
  let h := fun (x : Torus m) (i : Fin N) (z : ℂ) =>
    MvPolynomial.eval (j.removeNth (Φ (ray x z))) (P i)
  let b := fun i (v : Fin (d + 1) → ℂ) => windowBlaschke (t i) (ξ i) (v j)
  let B := fun i z => b i (Φ z) * G i z
  have hG (i : Fin N) : DifferentiableOn ℂ (G i) (polydisc m) :=
    (polynomialWindowPeak_differentiableOn j (a := a i) (hsize i).1 (hsize i).2 L (P i)).comp hd hΦ
  have hBd (i : Fin N) : DifferentiableOn ℂ (B i) (polydisc m) := by
    have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
    have hconst (c : ℂ) : Differentiable ℂ (fun _ : Fin (d + 1) → ℂ => c) :=
      differentiable_const c
    have hD : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => windowDenom (t i) (ξ i) (w j)) :=
      (hconst 1).fun_sub ((hconst _).fun_mul hj)
    have hN : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j - windowNode (t i) (ξ i)) :=
      hj.fun_sub (hconst _)
    have hb : DifferentiableOn ℂ (b i) (polydisc (d + 1)) := by
      unfold b windowBlaschke
      simp only [div_eq_mul_inv]
      exact hN.differentiableOn.fun_mul (hD.differentiableOn.inv fun v hv =>
        norm_pos_iff.mp ((hsize i).1.trans_le
          (window_denom_lower (hsize i).1 (hsize i).2 (hξ i) (hv j).le)))
    exact (hb.comp hd hΦ).fun_mul (hG i)
  have hBG (i : Fin N) (z : Fin m → ℂ) (hz : z ∈ polydisc m) : ‖B i z‖ ≤ ‖G i z‖ := by
    change ‖b i (Φ z) * G i z‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (window_blaschke_le_one (hsize i).1 (hsize i).2 (hξ i) (hΦ hz j).le)
  have hclosed : IsCompact (closedPolydisc (d + 1)) := by
    have he : closedPolydisc (d + 1) =
        (Set.univ.pi fun _ => closedBall (0:ℂ) 1) := by
      ext w
      simp [closedPolydisc, Set.mem_pi, mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hGb (i : Fin N) : ∃ M : ℝ, ∀ z ∈ polydisc m, ‖G i z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hclosed.exists_bound_of_continuousOn
      (polynomialWindowPeak_continuousOn j (a := a i) (hsize i).1 (hsize i).2 L (P i))
    exact ⟨M, fun z hz => hM _ (fun k => (hΦ hz k).le)⟩
  have hGf (i : Fin N) : polyHardy p (G i) ≠ ∞ := by
    obtain ⟨M, hM⟩ := hGb i
    exact bounded_polyHardy_ne_top hp hM
  have hBf (i : Fin N) : polyHardy p (B i) ≠ ∞ := by
    obtain ⟨M, hM⟩ := hGb i
    exact bounded_polyHardy_ne_top hp (fun z hz => (hBG i z hz).trans (hM z hz))
  have hu (x : Torus m) : DifferentiableOn ℂ (u x) unitDisc := by
    have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
    exact slice_diff (hj.comp_differentiableOn hd) x
  refine H m t hsize ξ hξ u E G B h
    (fun _ _ _ _ => rfl) hG hBd hGf hBf hBG (fun _ _ _ _ => rfl) ?_
  intro x i z hz hdisc
  exact ⟨(hΦ (ray_maps x hdisc) j).le, discWindow_chord (hsize i).2 (hE x i z hz),
    (hu x z hdisc).differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hdisc)⟩


theorem polynomialWindowPeak_separation_pullback {N : ℕ} {p c : ℝ}
    (hp : 0 < p) (hc : 7 ≤ c) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {m d : ℕ}
      {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
      (_hd : DifferentiableOn ℂ Φ (polydisc m))
      (_hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
      {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
      (_hσ : Tendsto σ atTop atTop)
      (_ht : ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
      (j : Fin (d + 1)) (a t : Fin N → ℝ)
      (_hsize : ∀ i, 0 < t i ∧ t i ≤ 1) (P : Fin N → MvPolynomial (Fin d) ℂ)
      (E : Torus m → Fin N → Set ℂ)
      (_hE : ∀ u i z, z ∈ E u i → Φ (ray u z) j ∈ discWindow (a i) (t i)),
      familyAreaPower (coneProduct m) (fun u => areaMeasure.restrict (cone c u.2)) p
        (fun u i => (E u.1 i).indicator (fun z =>
          deriv (fun w => Φ (ray u.1 w) j) z *
            MvPolynomial.eval (j.removeNth (Φ (ray u.1 z))) (P i) / (t i : ℂ))) ≤
      K * ∫⁻ w, ‖peakVector L a t (discAngle (w j)) ‖w j‖
          (fun i => MvPolynomial.eval (j.removeNth w) (P i))‖ₑ ^ p ∂(torusMeasure m).map W := by
  obtain ⟨K, hK, H⟩ := polynomialWindowPeak_separation (N := N) hp hc L
  let C := khLow p * khHigh ⌈p/2⌉₊
  have hC : C ≠ ∞ := by
    unfold C khLow khHigh
    finiteness
  refine ⟨K * C, ENNReal.mul_ne_top hK hC, ?_⟩
  intro m d Φ hd hΦ W σ hσ ht j a t hsize P E hE
  have h₁ := H hd hΦ j a t hsize P E hE
  have h₂ := polynomialWindowPeak_pullback_bound hp hd hΦ hσ ht j a t L hsize P
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul' le_rfl h₂)


theorem polynomial_arcFamilyPower_ne_top {d N : ℕ}
    {p : ℝ} (hp : 0 ≤ p) (S : Fin N → Set Circle1) (P : Fin N → MvPolynomial (Fin d) ℂ) :
    arcFamilyPower ((torusMeasure d).map boundaryValues) p S
      (fun i w => MvPolynomial.eval w (P i)) ≠ ∞ := by
  let ν := (torusMeasure d).map (@boundaryValues d)
  let v := fun i (w : Fin d → ℂ) => MvPolynomial.eval w (P i)
  let v' := fun i (w : Fin d → ℂ) => v i (closedPolydiscRetract w)
  have hcompact : IsCompact (closedPolydisc d) := by
    have h : closedPolydisc d = (Set.univ.pi fun _ => closedBall (0:ℂ) 1) := by
      ext w
      simp [closedPolydisc, Set.mem_pi, mem_closedBall]
    rw [h]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hclosed : IsClosed (closedPolydisc d) := hcompact.isClosed
  have hν : ∀ᵐ w ∂ν, w ∈ closedPolydisc d :=
    (ae_map_iff (measurable_boundaryValues d).aemeasurable hclosed.measurableSet).mpr
      (ae_of_all _ fun u j => (Circle.norm_coe _).le)
  have hb (i : Fin N) : ∃ C : ℝ, ∀ w, ‖v' i w‖ ≤ C := by
    obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn
      (differentiable_mvPolynomial_eval (P i)).continuous.continuousOn
    exact ⟨C, fun w => hC _ (closedPolydiscRetract_mem w)⟩
  have he : arcFamilyPower ν p S v = arcFamilyPower ν p S v' := by
    unfold arcFamilyPower
    apply lintegral_congr_ae
    filter_upwards [hν] with w hw
    simp only [v', closedPolydiscRetract_eq hw]
  change arcFamilyPower ν p S v ≠ ∞
  rw [he]
  exact arcFamilyPower_ne_top ν hp S v' hb

theorem polynomialWindowPeak_pout_uniform {d : ℕ} {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Fin (d + 1) → ℂ)),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) → ∀ (j : Fin (d + 1)),
      (∃ M, DiscWindowTestBound μ ((torusMeasure d).map boundaryValues)
        (fun w => w j) j.removeNth
        (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P) p 1 M) →
      ∀ (s : ℝ) (N : ℕ) (a t : Fin N → ℝ)
      (P : Fin N → MvPolynomial (Fin d) ℂ),
      (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) →
      (vectorPower μ p (fun w i => polynomialWindowPeak j (a i) (t i) L (P i) w)) ^ (r/p) ≤
      K * (arcFamilyPower ((torusMeasure d).map boundaryValues) p
          (fun i => circleArc (a i) (t i)) (fun i w => MvPolynomial.eval w (P i))) ^ (r/p) *
        ∑' k : ℕ, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k *
          (oneCoordinateTestPowerConstant μ p (min ((2:ℝ)^k*s) 1) j)^(r/p) := by
  have hp := hr.trans hrp
  obtain ⟨K, hK, H⟩ := polar_peak_pout_uniform (X := Fin (d + 1) → ℂ) (Y := Fin d → ℂ) hr hrp hr1 L
  refine ⟨K, hK, ?_⟩
  intro μ hμ j hbound s N a t P ht
  let ν := (torusMeasure d).map (@boundaryValues d)
  let θ := fun w : Fin (d + 1) → ℂ => discAngle (w j)
  let ρ := fun w : Fin (d + 1) → ℂ => ‖w j‖
  let Q := fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P
  have hθ : Measurable θ := measurable_discAngle.comp (measurable_pi_apply j)
  have hρ : Measurable ρ := (measurable_pi_apply j).norm
  have hη : Measurable (j.removeNth : (Fin (d + 1) → ℂ) → Fin d → ℂ) :=
    Measurable.of_eval fun i => measurable_pi_apply (j.succAbove i)
  obtain ⟨M,hM⟩ := hbound
  have hpM := (discWindowTestBound_iff μ ν (fun w => w j) j.removeNth Q hp.le M
    (hμ.mono fun _ hw => hw j)).mp hM
  let v := fun i (w : Fin d → ℂ) => MvPolynomial.eval w (P i)
  let A := fun s => oneCoordinateTestPowerConstant μ p s j
  have hv (i : Fin N) : Measurable (v i) :=
    (differentiable_mvPolynomial_eval (P i)).continuous.measurable
  rw [vectorPower_euclidean _ hp.le]
  simp only [polynomialWindowPeak_polar]
  refine H μ ν N a t v θ ρ j.removeNth s A (fun i => ⟨(ht i).1,(ht i).2.2⟩)
    hv hθ hρ hη (hμ.mono fun w hw => ⟨norm_nonneg _, hw j⟩) ?_
  intro k
  let T := fun i => min ((2:ℝ)^k*t i) 1
  have hT (i : Fin N) : 0 < T i ∧ T i ≤ min ((2:ℝ)^k*s) 1 ∧ T i ≤ 1 :=
    ⟨lt_min (mul_pos (by positivity) (ht i).1) zero_lt_one,
      min_le_min (mul_le_mul_of_nonneg_left (ht i).2.1 (by positivity)) le_rfl, min_le_right _ _⟩
  have hfin := polynomial_arcFamilyPower_ne_top hp.le (fun i => expandedArc (a i) (T i) 1) P
  have hm : PolarTestBound μ ν θ ρ j.removeNth Q p (min ((2:ℝ)^k*s) 1) M :=
    fun n b τ f hτ hf => hpM n b τ f (fun i => ⟨(hτ i).1,(hτ i).2.2,(hτ i).2.2⟩) hf
  have h := polarTestConstant_controls μ ν θ ρ j.removeNth Q p _ N a T v hT
      (fun i => ⟨P i, rfl⟩) ⟨M,hm⟩ hfin
  unfold A
  rw [oneCoordinateTestPowerConstant_eq_polar μ hp.le hμ]
  simpa only [T, expandedArc_relength, expandedVector_relength, θ, ρ] using h

theorem polynomialWindowPeak_pout {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1))
    {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1)
    (j : Fin (d + 1)) (L : ℕ)
    (hbound : ∃ M, DiscWindowTestBound μ ((torusMeasure d).map boundaryValues)
      (fun w => w j) j.removeNth
      (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P) p 1 M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (s : ℝ) (N : ℕ) (a t : Fin N → ℝ)
      (P : Fin N → MvPolynomial (Fin d) ℂ),
      (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) →
      (vectorPower μ p (fun w i => polynomialWindowPeak j (a i) (t i) L (P i) w)) ^ (r / p) ≤
      K * (arcFamilyPower ((torusMeasure d).map boundaryValues) p
          (fun i => circleArc (a i) (t i)) (fun i w => MvPolynomial.eval w (P i))) ^ (r / p) *
        ∑' k : ℕ, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k *
          (oneCoordinateTestPowerConstant μ p (min ((2:ℝ)^k*s) 1) j)^(r/p) := by
  obtain ⟨K, hK, H⟩ := polynomialWindowPeak_pout_uniform (d := d) hr hrp hr1 L
  exact ⟨K, hK, H μ hμ j hbound⟩

theorem polynomialWindowPeak_separation_pullback_uniform {p c : ℝ}
    (hp : 0 < p) (hc : 7 ≤ c) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {N m d : ℕ}
      {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
      (_hd : DifferentiableOn ℂ Φ (polydisc m))
      (_hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
      {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
      (_hσ : Tendsto σ atTop atTop)
      (_ht : ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
      (j : Fin (d + 1)) (a t : Fin N → ℝ)
      (_hsize : ∀ i, 0 < t i ∧ t i ≤ 1) (P : Fin N → MvPolynomial (Fin d) ℂ)
      (E : Torus m → Fin N → Set ℂ)
      (_hE : ∀ u i z, z ∈ E u i → Φ (ray u z) j ∈ discWindow (a i) (t i)),
      familyAreaPower (coneProduct m) (fun u => areaMeasure.restrict (cone c u.2)) p
        (fun u i => (E u.1 i).indicator (fun z =>
          deriv (fun w => Φ (ray u.1 w) j) z *
            MvPolynomial.eval (j.removeNth (Φ (ray u.1 z))) (P i) / (t i : ℂ))) ≤
      K * ∫⁻ w, ‖peakVector L a t (discAngle (w j)) ‖w j‖
          (fun i => MvPolynomial.eval (j.removeNth w) (P i))‖ₑ ^ p ∂(torusMeasure m).map W := by
  have hC : 0 < 1 + Real.pi := by positivity
  obtain ⟨K₁, hK₁, H₁⟩ := window_separation_hardy_uniform hp hc hC L
  let C := khLow p * khHigh ⌈p / 2⌉₊
  have hC_ne : C ≠ ∞ := by
    unfold C khLow khHigh
    finiteness
  refine ⟨K₁ * C, ENNReal.mul_ne_top hK₁ hC_ne, ?_⟩
  intro N m d Φ hd hΦ W σ hσ ht j a t hsize P E hE
  let ξ := fun i => boundaryPoint (a i : Circle1)
  have hξ (i : Fin N) : ‖ξ i‖ = 1 := Circle.norm_coe _
  let G := fun i => polynomialWindowPeak j (a i) (t i) L (P i) ∘ Φ
  let u := fun (x : Torus m) (z : ℂ) => Φ (ray x z) j
  let h := fun (x : Torus m) (i : Fin N) (z : ℂ) =>
    MvPolynomial.eval (j.removeNth (Φ (ray x z))) (P i)
  let b := fun i (v : Fin (d + 1) → ℂ) => windowBlaschke (t i) (ξ i) (v j)
  let B := fun i z => b i (Φ z) * G i z
  have hG (i : Fin N) : DifferentiableOn ℂ (G i) (polydisc m) :=
    (polynomialWindowPeak_differentiableOn j (a := a i) (hsize i).1 (hsize i).2 L (P i)).comp hd hΦ
  have hBd (i : Fin N) : DifferentiableOn ℂ (B i) (polydisc m) := by
    have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
    have hconst (c : ℂ) : Differentiable ℂ (fun _ : Fin (d + 1) → ℂ => c) :=
      differentiable_const c
    have hD : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => windowDenom (t i) (ξ i) (w j)) :=
      (hconst 1).fun_sub ((hconst _).fun_mul hj)
    have hN : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j - windowNode (t i) (ξ i)) :=
      hj.fun_sub (hconst _)
    have hb : DifferentiableOn ℂ (b i) (polydisc (d + 1)) := by
      unfold b windowBlaschke
      simp only [div_eq_mul_inv]
      exact hN.differentiableOn.fun_mul (hD.differentiableOn.inv fun v hv =>
        norm_pos_iff.mp ((hsize i).1.trans_le
          (window_denom_lower (hsize i).1 (hsize i).2 (hξ i) (hv j).le)))
    exact (hb.comp hd hΦ).fun_mul (hG i)
  have hBG (i : Fin N) (z : Fin m → ℂ) (hz : z ∈ polydisc m) : ‖B i z‖ ≤ ‖G i z‖ := by
    change ‖b i (Φ z) * G i z‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (window_blaschke_le_one (hsize i).1 (hsize i).2 (hξ i) (hΦ hz j).le)
  have hclosed : IsCompact (closedPolydisc (d + 1)) := by
    have he : closedPolydisc (d + 1) = (Set.univ.pi fun _ => closedBall (0 : ℂ) 1) := by
      ext w; simp [closedPolydisc, Set.mem_pi, mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hGb (i : Fin N) : ∃ M : ℝ, ∀ z ∈ polydisc m, ‖G i z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hclosed.exists_bound_of_continuousOn
      (polynomialWindowPeak_continuousOn j (a := a i) (hsize i).1 (hsize i).2 L (P i))
    exact ⟨M, fun z hz => hM _ (fun k => (hΦ hz k).le)⟩
  have hGf (i : Fin N) : polyHardy p (G i) ≠ ∞ := by
    obtain ⟨M, hM⟩ := hGb i; exact bounded_polyHardy_ne_top hp hM
  have hBf (i : Fin N) : polyHardy p (B i) ≠ ∞ := by
    obtain ⟨M, hM⟩ := hGb i; exact bounded_polyHardy_ne_top hp (fun z hz => (hBG i z hz).trans (hM z hz))
  have hu (x : Torus m) : DifferentiableOn ℂ (u x) unitDisc := by
    have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
    exact slice_diff (hj.comp_differentiableOn hd) x
  have h₁ := H₁ m t hsize ξ hξ u E G B h (fun _ _ _ _ => rfl) hG hBd hGf hBf hBG
    (fun _ _ _ _ => rfl) fun x i z hz hdisc =>
      ⟨(hΦ (ray_maps x hdisc) j).le, discWindow_chord (hsize i).2 (hE x i z hz),
        (hu x z hdisc).differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hdisc)⟩
  have h₂ := polynomialWindowPeak_pullback_bound hp hd hΦ hσ ht j a t L hsize P
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul' le_rfl h₂)

end PolydiscLean

