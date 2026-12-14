import PolydiscLean.SchBlock
open Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schGap (n k : Fin d → ℕ) := (schFactor (k-n))⁻¹ * (schFactor (n-k))⁻¹

def schGapBound (d : ℕ) (p : ℝ) := (∑' h : Fin d → ℕ, (schFactor h)⁻¹ ^ p)^2

theorem schGapBound_finite (d : ℕ) {p : ℝ} (hp : 0 < p) : schGapBound d p ≠ ∞ :=
  ENNReal.pow_ne_top (sch_factor_sum_ne_top d hp)

theorem schGap_symm (n k : Fin d → ℕ) : schGap n k = schGap k n := mul_comm _ _

theorem schGap_pos (n k : Fin d → ℕ) : 0 < schGap n k :=
  ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (schFactor_finite _))
    (ENNReal.inv_ne_zero.mpr (schFactor_finite _))

theorem schGap_finite (n k : Fin d → ℕ) : schGap n k ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (schFactor_pos _).ne')
    (ENNReal.inv_ne_top.mpr (schFactor_pos _).ne')

theorem schGap_sum (n : Fin d → ℕ) {p : ℝ} (hp : 0 < p) :
    (∑' k, schGap n k ^ p) ≤ schGapBound d p := by
  let e := fun k : Fin d → ℕ => (k-n,n-k)
  have hi : Function.Injective e := by
    intro k l he
    funext j
    have h1 : k j - n j = l j - n j := congrFun (congrArg Prod.fst he) j
    have h2 : n j - k j = n j - l j := congrFun (congrArg Prod.snd he) j
    omega
  let f := fun h : Fin d → ℕ => (schFactor h)⁻¹ ^ p
  have h := tsum_comp_le_tsum_of_injective hi
    (fun z : (Fin d → ℕ) × (Fin d → ℕ) => f z.1 * f z.2)
  rw [ENNReal.tsum_prod'] at h
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right] at h
  unfold schGapBound schGap
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,sq]
  exact h

theorem schVolume_level (n : Fin d → ℕ) (u : SchOffset n) :
    ENNReal.ofReal (schVolume (schAt n u)) = (schFactor n)⁻¹ := by
  rw [schVolume,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (scaleWidth_pos _).le)]
  simp only [schAt,scaleWidth,ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,
    Finset.prod_pow_eq_pow_sum,schFactor,ENNReal.inv_pow]

theorem schGap_identity (n k : Fin d → ℕ) :
    (schFactor n)⁻¹ * schFactor k * ((schFactor (k-n))⁻¹)^2 = schGap n k := by
  have he : schFactor k * schFactor (n-k) = schFactor n * schFactor (k-n) := by
    simp only [schFactor,← pow_add,← sum_add_distrib,Pi.sub_apply]
    congr 1
    exact sum_congr rfl fun j _ => by omega
  have hx : schFactor k = schFactor n * schFactor (k-n) * (schFactor (n-k))⁻¹ := by
    rw [← he,mul_assoc,ENNReal.mul_inv_cancel (schFactor_pos _).ne' (schFactor_finite _),mul_one]
  rw [hx,sq,schGap]
  calc
    _ = ((schFactor n)⁻¹ * schFactor n) *
      (schFactor (k-n) * (schFactor (k-n))⁻¹) * ((schFactor (k-n))⁻¹ * (schFactor (n-k))⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (schFactor_pos _).ne' (schFactor_finite _),
      ENNReal.mul_inv_cancel (schFactor_pos _).ne' (schFactor_finite _),one_mul,one_mul]

end
end PolydiscLean

