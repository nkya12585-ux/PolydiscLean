import PolydiscLean.SchPoissonLevel
import PolydiscLean.SchTorus
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schAt (n : Fin d → ℕ) (k : SchOffset n) : SchIndex d := fun j => ⟨n j,k j⟩
def schCenter (R : SchIndex d) : Fin d → ℂ := fun j => schNode (R j)
theorem schCenter_mem (R : SchIndex d) : schCenter R ∈ polydisc d := fun j => schNode_lt _

theorem schPoisson_positive {z : Fin d → ℂ} (hz : z ∈ polydisc d) (x : Torus d) :
    0 < schPoisson z x := prod_pos fun j _ => discPoisson_pos (hz j) _

theorem schPoisson_compare_pi {z : Fin d → ℂ} {R : SchIndex d}
    (hz : z ∈ schCell R) (x : Torus d) :
    schPoisson z x ≤ 338^d * schPoisson (schCenter R) x := by
  have h : z ∈ polydisc d := by rw [← schCell_partition]; exact Set.mem_iUnion.mpr ⟨R,hz⟩
  have hh := prod_le_prod₀ (s := univ)
    (fun j _ => (discPoisson_pos (h j) (x j)).le) (fun j _ => schPoisson_cell (hz j) (x j))
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,schPoisson,schCenter] using hh

theorem schPoisson_sum_pi (n : Fin d → ℕ) (x : Torus d) :
    ∑ k : SchOffset n, schVolume (schAt n k) * schPoisson (schCenter (schAt n k)) x ≤
      (338:ℝ)^d := by
  let f := fun j (l : Fin (2^n j)) => scaleWidth (n j) * discPoisson (schNode ⟨n j,l⟩) (x j)
  have h : ∏ j, ∑ l, f j l ≤ ∏ _j : Fin d, (338:ℝ) := by
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun l _ => ?_) (fun j _ => schPoisson_level _ _)
    exact mul_nonneg (scaleWidth_pos _).le (discPoisson_pos (schNode_lt _) _).le
  rw [Fintype.prod_sum] at h
  simpa only [f,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,schVolume,schAt,
    schPoisson,schCenter] using h

def schSample (R : SchIndex d) (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :=
  ∫ x, schPoisson (schCenter R) x * ‖schPolynomial s c (schTorus x)‖^2 ∂torusMeasure d

theorem schSample_bound {z : Fin d → ℂ} {R : SchIndex d}
    (hz : z ∈ schCell R) (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    ‖schPolynomial s c z‖^2 ≤ 338^d * schSample R s c := by
  have h : z ∈ polydisc d := by rw [← schCell_partition]; exact Set.mem_iUnion.mpr ⟨R,hz⟩
  refine (schPoisson_square h s c).trans ?_
  have hf := ((schPolynomial_continuous s c).comp schTorus_continuous).norm.pow 2
  rw [schSample,← integral_const_mul]
  have hi {u : Fin d → ℂ} (hu : u ∈ polydisc d) :
      Integrable (fun x => schPoisson u x * ‖schPolynomial s c (schTorus x)‖^2) (torusMeasure d) :=
    ((schPoisson_continuous hu).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hi h) ((hi (schCenter_mem R)).const_mul _) fun x => ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (schPoisson_compare_pi hz x) (sq_nonneg _)

theorem schSample_sum (n : Fin d → ℕ) (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    ∑ k : SchOffset n, schVolume (schAt n k) * schSample (schAt n k) s c ≤
      (338:ℝ)^d * ∑ a ∈ s, ‖c a‖^2 := by
  let g := fun x => ‖schPolynomial s c (schTorus x)‖^2
  have hg : Continuous g := ((schPolynomial_continuous s c).comp schTorus_continuous).norm.pow 2
  have hi (k : SchOffset n) : Integrable (fun x => schVolume (schAt n k) *
      (schPoisson (schCenter (schAt n k)) x * g x)) (torusMeasure d) :=
    (((schPoisson_continuous (schCenter_mem _)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  change ∑ k : SchOffset n, schVolume (schAt n k) *
    (∫ x, schPoisson (schCenter (schAt n k)) x * g x ∂torusMeasure d) ≤ _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => hi k),← schPolynomial_parseval,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun k _ => hi k))
    ((hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) fun x => ?_
  simp only [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (schPoisson_sum_pi n x) (sq_nonneg _)

end
end PolydiscLean

