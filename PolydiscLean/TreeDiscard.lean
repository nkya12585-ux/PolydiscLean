import PolydiscLean.TreeDamping
open Finset MeasureTheory
namespace PolydiscLean
noncomputable section

def treeIndex : (ℕ × ℕ) ↪ Index2 :=
  ⟨fun p => ((p.1 : ℤ),(p.2 : ℤ)), fun p q h => by cases p; cases q; simp_all⟩

def treeNat (u : Index2) := (u.1.toNat,u.2.toNat)

@[simp] theorem treeNat_index (u : ℕ × ℕ) : treeNat (treeIndex u) = u := by
  change ((u.1 : ℤ).toNat,(u.2 : ℤ).toNat) = u
  simp

theorem treeWindow_eq (B L K i : ℕ) (U : Finset (ℕ × ℕ)) :
    ((U.map treeIndex).filter fun u => u ∈ freqWindow B L K i) =
      ((freqWindow B L K i).filter fun u => treeNat u ∈ U) := by
  ext u
  simp only [mem_filter,mem_map]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact ⟨h,by simpa using ha⟩
  · rintro ⟨h,ha⟩
    refine ⟨⟨treeNat u,ha,?_⟩,h⟩
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    exact congrArg treeIndex (treeNat_index a)

theorem treeWeight_le {D : ℕ} (B K i : ℕ) (c : Digit D → ℂ)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (t : ℂ))
    (z : Torus2) : ‖weight B K i c z‖ ≤ (2 : ℝ)^K := by
  unfold weight
  rw [norm_prod]
  refine le_trans (b := ∏ _ : Fin K, (2 : ℝ)) (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (by simp)
  intro j _
  obtain ⟨a,ha,hb,he⟩ := hF (pathFreq B K i j) (pathFreq B K (2^K-1-i) j) z
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact hb

def treeCoeff (B K : ℕ) (t : ℝ) (i : ℕ) (f : ℕ × ℕ → ℂ) (u : Index2) :=
  f (treeNat u) * treeDamping B K t i (treeNat u)

theorem tree_discard {B D K L : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 < t)
    (hL : (2 : ℝ)^K * Real.exp (-t * L)^2 ≤ 1)
    (i : ℕ) (c : Digit D → ℂ)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ))
    (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (∫ z, ‖weight B K i c z‖ *
      ‖poly ((U.map treeIndex).filter fun u => u ∉ freqWindow B L K i)
        (treeCoeff B K t i f) z‖ ^ 2 ∂haar2) ≤ ∑ u ∈ U, ‖f u‖ ^ 2 := by
  let S := (U.map treeIndex).filter fun u => u ∉ freqWindow B L K i
  let P := poly S (treeCoeff B K t i f)
  have hw : Continuous (weight B K i c) := cont_variable B K i (fun _ => c)
  have hp : Continuous (fun z => ‖P z‖ ^ 2) := (cont_poly _ _).norm.pow 2
  refine le_trans (b := ∫ z, (2 : ℝ)^K * ‖P z‖^2 ∂haar2) ?_ ?_
  · exact integral_mono ((hw.norm.mul hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun z =>
        mul_le_mul_of_nonneg_right (treeWeight_le B K i c hF z) (sq_nonneg _))
  unfold P
  rw [integral_const_mul,parseval2,Finset.mul_sum]
  refine le_trans (b := ∑ u ∈ S, ‖f (treeNat u)‖^2) (sum_le_sum ?_) ?_
  · intro u hu
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    obtain ⟨v,_,rfl⟩ := mem_map.mp hu
    have hd := (treeDamping_bounds hB ht K i v).2 L hn
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (show 0 ≤ (2 : ℝ)^K by positivity)).trans hL
    rw [treeCoeff,treeNat_index,norm_mul,mul_pow,mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) h
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) ?_
    simp [sum_map]

end
end PolydiscLean

