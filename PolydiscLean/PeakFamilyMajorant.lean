import PolydiscLean.PeakDecay
import PolydiscLean.CellNeighbors
import PolydiscLean.PowerMinkowski
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset MeasureTheory
open scoped ENNReal

namespace PolydiscLean
noncomputable section

theorem euclidean_norm_mono {I : Type*} [Fintype I] {x y : EuclideanSpace ℂ I}
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem peak_family_majorant {I : Type*} [Fintype I]
    (H : EuclideanSpace ℂ I) (F : ℕ → EuclideanSpace ℂ I) (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (h : ∀ i, ∃ k, ‖H i‖ ≤ w k * ‖F k i‖) :
    ‖H‖ₑ ≤ ∑' k, ENNReal.ofReal (w k) * ‖F k‖ₑ := by
  classical
  choose k hk using h
  let S := univ.image k
  let G : ℕ → EuclideanSpace ℂ I := fun j => WithLp.toLp 2
    (fun i => if k i = j then H i else 0)
  have e : ∑ j ∈ S, G j = H := by
    ext i
    simp only [G,WithLp.ofLp_sum,Finset.sum_apply]
    rw [sum_eq_single (k i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => False.elim (h (mem_image_of_mem k (mem_univ i)))
  have b (j : ℕ) : ‖G j‖ ≤ w j * ‖F j‖ := by
    rw [← abs_of_nonneg (hw j), ← Real.norm_eq_abs, ← norm_smul]
    apply euclidean_norm_mono
    intro i
    change ‖(if k i = j then H i else 0)‖ ≤ ‖w j • F j i‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw j)]
    split
    · rename_i he
      exact he ▸ hk i
    · simp [mul_nonneg (hw j) (norm_nonneg _)]
  calc
    ‖H‖ₑ = ENNReal.ofReal ‖H‖ := (ofReal_norm _).symm
    _ ≤ ∑ j ∈ S, ENNReal.ofReal (w j) * ‖F j‖ₑ := by
      rw [← e]
      apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      apply sum_le_sum
      intro j _
      simpa only [ENNReal.ofReal_mul (hw j),ofReal_norm] using ENNReal.ofReal_le_ofReal (b j)
    _ ≤ _ := sum_le_tsum _

theorem select_enlarged_peak {x a ρ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) :
    ∃ k : ℕ, (x : Circle1) ∈ expandedArc a t (2^k) ∧
      1-ρ ≤ min ((2:ℝ)^k*t) 1 ∧
      ‖windowPeak t (boundaryPoint (a : Circle1)) ((ρ:ℂ)*boundaryPoint (x : Circle1)) L‖
        ≤ (6/(2:ℝ)^k)^L := by
  classical
  obtain ⟨n,hn⟩ := nearest_lift x a
  let y := x+(n:ℝ)
  let ξ := boundaryPoint (x : Circle1)
  let ζ := boundaryPoint (a : Circle1)
  let u := (ρ:ℂ)*ξ
  have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
  have hζ : ‖ζ‖ = 1 := Circle.norm_coe _
  have hu : ‖u‖ = ρ := by
    rw [show u = (ρ:ℂ)*ξ from rfl,norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hρ]
  have hr : 1-ρ ≤ ‖u-ζ‖ := by
    have e := norm_sub_norm_le ζ u
    rwa [hζ,hu,norm_sub_rev] at e
  have shift : (y : Circle1) = (x : Circle1) := circle_shift _ _
  have hch := chord_lower hn
  rw [shift] at hch
  have hdist : ‖ξ-u‖ = 1-ρ := by
    rw [show ξ-u = ((1-(ρ:ℂ))*ξ) by unfold u; ring,norm_mul,hξ,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hc := norm_add_le (ξ-u) (u-ζ)
  rw [show ξ-u+(u-ζ)=ξ-ζ by ring,hdist] at hc
  let δ := max (1-ρ) (2*|y-a|)
  have hδ1 : δ ≤ 1 := max_le (by linarith) (by linarith [hn])
  have hδd : δ ≤ ‖u-ζ‖ := by
    apply max_le hr
    change 4*|y-a| ≤ ‖ξ-ζ‖ at hch
    linarith
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (δ/t) (by norm_num : (1:ℝ)<2)
  have ex : ∃ k : ℕ, δ ≤ (2:ℝ)^k*t := ⟨N, (div_lt_iff₀ ht).mp hN |>.le⟩
  let k := Nat.find ex
  have hkt : δ ≤ (2:ℝ)^k*t := Nat.find_spec ex
  have hmin : δ ≤ min ((2:ℝ)^k*t) 1 := le_min hkt hδ1
  refine ⟨k, ⟨y, ?_, shift⟩, (le_max_left _ _).trans hmin, ?_⟩
  · obtain ⟨lo,hi⟩ := abs_le.mp (show |y-a| ≤ min ((2:ℝ)^k*t) 1 / 2 by
      linarith [(le_max_right (1-ρ) (2*|y-a|)).trans hmin])
    exact ⟨by linarith,by linarith⟩
  · have hden : (2:ℝ)^k*t ≤ 2*(t+‖u-ζ‖) := by
      by_cases h0 : k = 0
      · rw [h0,pow_zero,one_mul]
        linarith [norm_nonneg (u-ζ)]
      · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have H : (2:ℝ)^j*t < δ := not_le.mp (Nat.find_min ex (show j < k by omega))
        rw [hj,pow_succ]
        nlinarith [H.trans_le hδd]
    apply (peak_decay ht ht1 hζ (hu.trans_le hρ1) L).trans
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0:ℝ) ≤ 3)]

def polarWindow (a t c : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 : Circle1) ∈ expandedArc a t c ∧ 1-x.2 ≤ min (c*t) 1}

open Classical in
def peakVector {I : Type*} (L : ℕ) (a t : I → ℝ) (x ρ : ℝ) (v : I → ℂ) :
    EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i =>
    windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ:ℂ)*boundaryPoint (x : Circle1)) L * v i)

open Classical in
def expandedVector {I : Type*} (k : ℕ) (a t : I → ℝ) (x ρ : ℝ) (v : I → ℂ) :
    EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => if (x,ρ) ∈ polarWindow (a i) (t i) (2^k) then v i else 0)

theorem polar_peak_majorant {I : Type*} [Fintype I] (L : ℕ) (a t : I → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ 1) {x ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : I → ℂ) :
    ‖peakVector L a t x ρ v‖ₑ ≤
      ∑' k, ENNReal.ofReal ((6/(2:ℝ)^k)^L) * ‖expandedVector k a t x ρ v‖ₑ := by
  classical
  apply peak_family_majorant _ _ _ (fun _ => by positivity)
  intro i
  obtain ⟨k,hk,hr,hpeak⟩ := select_enlarged_peak (x := x) (a := a i) (ht i).1 (ht i).2 hρ hρ1 L
  refine ⟨k,?_⟩
  have he : (x,ρ) ∈ polarWindow (a i) (t i) (2^k) := ⟨hk,hr⟩
  change ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) ((ρ:ℂ)*boundaryPoint (x : Circle1)) L * v i‖ ≤
    (6/(2:ℝ)^k)^L * ‖(if (x,ρ) ∈ polarWindow (a i) (t i) (2^k) then v i else 0)‖
  rw [ite_eq_left he,norm_mul]
  exact mul_le_mul_of_nonneg_right hpeak (norm_nonneg _)

theorem polar_peak_integral {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (L : ℕ) (a t : I → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    {p r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ≤ p)
    (θ ρ : X → ℝ) (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x ∧ ρ x ≤ 1) (v : X → I → ℂ)
    (hm : ∀ k, Measurable (fun x => ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ))
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ k, (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ^p ∂μ) ^ (r/p) ≤ b k) :
    (∫⁻ x, ‖peakVector L a t (θ x) (ρ x) (v x)‖ₑ^p ∂μ) ^ (r/p) ≤
      ∑' k, (ENNReal.ofReal ((6/(2:ℝ)^k)^L))^r * b k := by
  exact window_weighted_majorant μ hr hr1 hrp
    (fun x => ‖peakVector L a t (θ x) (ρ x) (v x)‖ₑ)
    (fun k x => ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ)
    (fun k => ENNReal.ofReal ((6/(2:ℝ)^k)^L)) b
    (fun _ => ENNReal.ofReal_ne_top) hm
    (hρ.mono (fun x hx => polar_peak_majorant L a t ht hx.1 hx.2 (v x))) hb

theorem geometric_peak_factor (L k : ℕ) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal ((6/(2:ℝ)^k)^L))^r * ENNReal.ofReal ((2:ℝ)^k) =
      ENNReal.ofReal ((6:ℝ)^((L:ℝ)*r)) *
        (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k := by
  rw [ENNReal.ofReal_pow (by positivity),← ENNReal.rpow_natCast_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),

    div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_natCast ((2:ℝ)^(-((L:ℝ)*r-1))) k, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

theorem polar_peak_geometric_integral {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (L : ℕ) (a t : I → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    {p r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ≤ p)
    (θ ρ : X → ℝ) (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x ∧ ρ x ≤ 1) (v : X → I → ℂ)
    (hm : ∀ k, Measurable (fun x => ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ))
    (K : ℝ≥0∞) (B : ℕ → ℝ≥0∞)
    (hb : ∀ k, (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ^p ∂μ) ^ (r/p) ≤
      ENNReal.ofReal ((2:ℝ)^k) * (K * B k)) :
    (∫⁻ x, ‖peakVector L a t (θ x) (ρ x) (v x)‖ₑ^p ∂μ) ^ (r/p) ≤
      ENNReal.ofReal ((6:ℝ)^((L:ℝ)*r)) * K *
        ∑' k, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k * B k := by
  apply (polar_peak_integral μ L a t ht hr hr1 hrp θ ρ hρ v hm _ hb).trans
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro k
  dsimp only
  rw [← mul_assoc ((ENNReal.ofReal ((6/(2:ℝ)^k)^L))^r), geometric_peak_factor L k hr]
  exact le_of_eq (by ac_rfl)

end
end PolydiscLean

