import PolydiscLean.ChordLower
import PolydiscLean.ExpandedArc
open Set Metric
namespace PolydiscLean

theorem nearest_lift (x y : ℝ) :
    ∃ n : ℤ, |x+(n:ℝ)-y| ≤ 1/2 := by
  let j := ⌊x-y+1/2⌋
  have lo : (j:ℝ) ≤ x-y+1/2 := Int.floor_le _
  have hi : x-y+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨-j,?_⟩
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith

theorem nearby_cells {x y t ρ σ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hσ₀ : 0 ≤ σ) (hρ : ρ ≤ 1) (hσ : σ ≤ 1)
    (hd : 1-ρ ≤ t) (ht : 0 < t)
    (hclose : dist ((ρ:ℂ)*boundaryPoint (x : Circle1)) ((σ:ℂ)*boundaryPoint (y : Circle1)) < t/8) :
    ∃ n : ℤ, |x+(n:ℝ)-y| ≤ (9/16)*t := by
  let ξ := boundaryPoint (x : Circle1)
  let η := boundaryPoint (y : Circle1)
  have hζ (s : ℝ) (u : ℂ) (hs : s ≤ 1) (hu : ‖u‖=1) :
      ‖u-(s:ℂ)*u‖ = 1-s := by
    rw [← one_sub_mul,norm_mul,hu,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hrad : 1-σ ≤ 1-ρ + t/8 := by
    have h := norm_sub_norm_le ((ρ:ℂ)*ξ) ((σ:ℂ)*η)
    simp only [norm_mul,show ‖ξ‖=1 from Circle.norm_coe _,show ‖η‖=1 from Circle.norm_coe _,
      mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    rw [dist_eq_norm] at hclose
    rw [abs_of_nonneg hρ₀,abs_of_nonneg hσ₀] at h
    linarith
  have hch : ‖ξ-η‖ ≤ (9/4)*t := by
    have e : ξ-η = (ξ-(ρ:ℂ)*ξ)+((ρ:ℂ)*ξ-(σ:ℂ)*η)+(σ:ℂ)*η-η := by ring
    have k : ‖ξ-η‖ ≤ ‖ξ-(ρ:ℂ)*ξ‖ + ‖(ρ:ℂ)*ξ-(σ:ℂ)*η‖ + ‖η-(σ:ℂ)*η‖ := by
      rw [e]
      rw [show (ξ-(ρ:ℂ)*ξ)+((ρ:ℂ)*ξ-(σ:ℂ)*η)+(σ:ℂ)*η-η =
        (ξ-(ρ:ℂ)*ξ)+((ρ:ℂ)*ξ-(σ:ℂ)*η)+((σ:ℂ)*η-η) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_sub_rev]))
    rw [hζ ρ ξ hρ (Circle.norm_coe _),hζ σ η hσ (Circle.norm_coe _)] at k
    rw [dist_eq_norm] at hclose
    linarith
  obtain ⟨n,h⟩ := nearest_lift x y
  refine ⟨n,?_⟩
  have k := chord_lower h
  rw [circle_shift] at k
  change ‖boundaryPoint (x : Circle1)-boundaryPoint (y : Circle1)‖ ≤ _ at hch
  linarith
end PolydiscLean
