import PolydiscLean.VectorAreaSigns
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def vectorCenter (p : ℝ) (G : ι → (Fin m → ℂ) → ℂ) :=
  (ENNReal.ofReal (variance (fun i => G i 0))) ^ (p/2)

theorem vector_scalar_area {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) {p c : ℝ}
    (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n) (hf : ∀ i, slicedArea p c (G i) ≠ ∞) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * (vectorCenter p G + vectorArea p c G) ≤
      khLow p * ∑ s, (‖mix G s 0‖ₑ ^ p + slicedArea p c (mix G s)) ∧
    ∑ s, (‖mix G s 0‖ₑ ^ p + slicedArea p c (mix G s)) ≤
      khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * (vectorCenter p G + vectorArea p c G) := by
  have a := kh_extended (fun i => G i 0) p hp n hn
  have b := vector_area_kh hg hp n hn hf
  unfold vectorCenter
  simp only [mix,sum_add_distrib,mul_add]
  exact ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩

theorem eq_area_vector {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) (n : ℕ) (hn : p/2 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℕ) (G : ι → (Fin m → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
      (∀ i, polyHardy p (G i) ≠ ∞) →
      vectorHardy p G ≤ C * (vectorCenter p G + vectorArea p c G) ∧
      vectorCenter p G + vectorArea p c G ≤ C * vectorHardy p G := by
  obtain ⟨A,hA,a⟩ := eq_area hp hc
  let C := khLow p * A * khHigh n
  refine ⟨C,by unfold C khLow khHigh; finiteness,?_⟩
  intro m G hg hf
  have f (i : ι) : slicedArea p c (G i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hA (hf i))
    exact le_add_self.trans (a m (G i) (hg i)).2
  let N : ℝ≥0∞ := Fintype.card (ι → Bool)
  have hz : N ≠ 0 := by unfold N; positivity
  have ht : N ≠ ∞ := by unfold N; finiteness
  let H := vectorHardy p G
  let E := vectorCenter p G + vectorArea p c G
  have u := hardy_kh hp n hn hg
  have v := vector_scalar_area hg hp n hn f
  have l := sum_le_sum (s := univ) (fun s _ => (a m (mix G s) (mix_diff hg s)).1)
  have r := sum_le_sum (s := univ) (fun s _ => (a m (mix G s) (mix_diff hg s)).2)
  rw [← mul_sum] at l r
  have forward : N * H ≤ N * (C * E) := by
    apply (u.1.trans (mul_le_mul' le_rfl (l.trans (mul_le_mul' le_rfl v.2)))).trans
    unfold C N E
    exact le_of_eq (by ac_rfl)
  have reverse : N * E ≤ N * (C * H) := by
    apply (v.1.trans (mul_le_mul' le_rfl (r.trans (mul_le_mul' le_rfl u.2)))).trans
    unfold C N H
    exact le_of_eq (by ac_rfl)
  constructor
  · have q := mul_le_mul' (le_refl N⁻¹) forward
    rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul,one_mul] at q
  · have q := mul_le_mul' (le_refl N⁻¹) reverse
    rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul,one_mul] at q
theorem bounded_polyHardy_ne_top {p : ℝ} (hp : 0 < p)
    {G : (Fin m → ℂ) → ℂ} {B : ℝ} (hB : ∀ z ∈ polydisc m, ‖G z‖ ≤ B) :
    polyHardy p G ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.rpow_lt_top_of_nonneg hp.le (ENNReal.ofReal_ne_top (r := B))).ne
  apply iSup_le
  intro r
  have h (u : Torus m) : ‖G (ray u r.val)‖ₑ ^ p ≤ ENNReal.ofReal B ^ p := by
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply hB _ (ray_maps u _)
    change ‖(r.val:ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
    exact r.property.2
  exact (lintegral_mono h).trans_eq (by simp)

theorem eq_area_vector_bounded {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℕ) (G : ι → (Fin m → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
      (∀ i, ∃ B : ℝ, ∀ z ∈ polydisc m, ‖G i z‖ ≤ B) →
      vectorHardy p G ≤ C * (vectorCenter p G + vectorArea p c G) ∧
      vectorCenter p G + vectorArea p c G ≤ C * vectorHardy p G := by
  obtain ⟨C,hC,h⟩ := eq_area_vector (ι := ι) hp hc _ (Nat.le_ceil (p/2))
  refine ⟨C,hC,fun m G hg hb => h m G hg (fun i => ?_)⟩
  obtain ⟨B,b⟩ := hb i
  exact bounded_polyHardy_ne_top hp b

omit [Fintype ι] [DecidableEq ι] in
theorem eq_area_vector_uniform {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) (n : ℕ) (hn : p / 2 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J]
      (m : ℕ) (G : J → (Fin m → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
      (∀ i, polyHardy p (G i) ≠ ∞) →
      vectorHardy p G ≤ C * (vectorCenter p G + vectorArea p c G) ∧
      vectorCenter p G + vectorArea p c G ≤ C * vectorHardy p G := by
  obtain ⟨A, hA, a⟩ := eq_area hp hc
  let C := khLow p * A * khHigh n
  refine ⟨C, by unfold C khLow khHigh; finiteness, ?_⟩
  intro J _ _ m G hg hf
  have f (i : J) : slicedArea p c (G i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hA (hf i))
    exact le_add_self.trans (a m (G i) (hg i)).2
  let N : ℝ≥0∞ := Fintype.card (J → Bool)
  have hz : N ≠ 0 := by unfold N; positivity
  have ht : N ≠ ∞ := by unfold N; finiteness
  let H := vectorHardy p G
  let E := vectorCenter p G + vectorArea p c G
  have u := hardy_kh hp n hn hg
  have v := vector_scalar_area hg hp n hn f
  have l := sum_le_sum (s := univ) (fun s _ => (a m (mix G s) (mix_diff hg s)).1)
  have r := sum_le_sum (s := univ) (fun s _ => (a m (mix G s) (mix_diff hg s)).2)
  rw [← mul_sum] at l r
  have forward : N * H ≤ N * (C * E) := by
    apply (u.1.trans (mul_le_mul' le_rfl (l.trans (mul_le_mul' le_rfl v.2)))).trans
    unfold C N E
    exact le_of_eq (by ac_rfl)
  have reverse : N * E ≤ N * (C * H) := by
    apply (v.1.trans (mul_le_mul' le_rfl (r.trans (mul_le_mul' le_rfl u.2)))).trans
    unfold C N H
    exact le_of_eq (by ac_rfl)
  constructor
  · have q := mul_le_mul' (le_refl N⁻¹) forward
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul, one_mul] at q
  · have q := mul_le_mul' (le_refl N⁻¹) reverse
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul, one_mul] at q
end
end PolydiscLean
