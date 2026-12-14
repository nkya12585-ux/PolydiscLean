import PolydiscLean.Counterexample.Sector
open MeasureTheory Finset
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section
abbrev Index2 := ℤ × ℤ
def poly (S : Finset Index2) (f : Index2 → ℂ) (z : Torus2) :=
  ∑ u ∈ S, f u * char2 u.1 u.2 z

def moment (W : Torus2 → ℂ) (u v : Index2) :=
  ∫ z, W z * char2 (-(v.1-u.1)) (-(v.2-u.2)) z ∂haar2

theorem cont_variable {D : ℕ} (B K i : ℕ) (c : Fin K → Digit D → ℂ) :
    Continuous (variableWeight B K i c) := by
  unfold variableWeight
  exact continuous_finsetProd _ fun j _ => continuous_finsetSum _ fun m _ =>
    continuous_const.mul (char2_cont _ _)

theorem pair_formula (W : Torus2 → ℂ) (S T : Finset Index2)
    (f g : Index2 → ℂ) (z : Torus2) :
    W z * (poly S f z * conj (poly T g z)) =
      ∑ u ∈ S, ∑ v ∈ T, (f u * conj (g v)) *
      (W z * char2 (-(v.1-u.1)) (-(v.2-u.2)) z) := by
  unfold poly
  rw [map_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  have e : conj (char2 v.1 v.2 z) = char2 (-v.1) (-v.2) z := by
    simp only [char2,map_mul,fourier_neg]
  rw [map_mul,e,neg_sub,neg_sub,sub_eq_add_neg,sub_eq_add_neg,← char2_mul]
  ring

theorem gram {W : Torus2 → ℂ} (hw : Continuous W) (S T : Finset Index2)
    (f g : Index2 → ℂ) :
    (∫ z, W z * (poly S f z * conj (poly T g z)) ∂haar2) =
      ∑ u ∈ S, ∑ v ∈ T, (f u * conj (g v)) * moment W u v := by
  have hint (u v : Index2) : Integrable (fun z => (f u * conj (g v)) *
      (W z * char2 (-(v.1-u.1)) (-(v.2-u.2)) z)) haar2 :=
    (continuous_const.mul (hw.mul (char2_cont _ _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [pair_formula]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro u _
    rw [integral_finsetSum _ fun v _ => hint u v]
    exact sum_congr rfl fun v _ => integral_const_mul _ _
  · exact fun u _ => integrable_finsetSum _ fun v _ => hint u v

variable {B D : ℕ}
theorem ordered_pair (hB : 2*D+2 ≤ B) (K i : ℕ) (c : Digit D → ℂ)
    (S T : Finset Index2) (f g : Index2 → ℂ)
    (ho : ∀ u ∈ S, ∀ v ∈ T, u.1 < v.1 ∧ u.2 ≤ v.2) :
    (∫ z, weight B K i c z * (poly S f z * conj (poly T g z)) ∂haar2) = 0 := by
  have hw : Continuous (weight B K i c) := cont_variable B K i (fun _ => c)
  rw [gram hw]
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  obtain ⟨a,b⟩ := ho u hu v hv
  unfold moment
  rw [weighted_orthogonal hB K i c _ _ (sub_pos.mpr a) (sub_nonneg.mpr b),mul_zero]

theorem sector_identity (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (S : Finset Index2) (f : Index2 → ℂ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, 2*|v.1-u.1| < pathFreq B K i r ∨
      2*|v.2-u.2| < pathFreq B K (2^K-1-i) r) :
    (∫ z, weight B K i c z * (poly S f z * conj (poly S f z)) ∂haar2) =
    ∫ z, variableWeight B K i (trim K r c) z * (poly S f z * conj (poly S f z)) ∂haar2 := by
  have hw : Continuous (weight B K i c) := cont_variable B K i (fun _ => c)
  rw [gram hw, gram (cont_variable _ _ _ _)]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  exact congrArg _ (trim_integral hB K i r c _ _ (hs u hu v hv))

end
end PolydiscLean
