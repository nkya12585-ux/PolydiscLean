import PolydiscLean.SchAveragePower
open MeasureTheory Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem sch_geometric (d : ℕ) (x : ℝ≥0∞) :
    (∑' h : Fin d → ℕ, x ^ (∑ j, h j)) = (∑' n : ℕ, x^n)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).tsum_eq]
    rw [ENNReal.tsum_prod']
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_add]
    simp_rw [ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right]
    ring

theorem sch_factor_sum_ne_top (d : ℕ) {s : ℝ} (hs : 0 < s) :
    (∑' h : Fin d → ℕ, (schFactor h)⁻¹ ^ s) ≠ ∞ := by
  have he (h : Fin d → ℕ) : (schFactor h)⁻¹ ^ s = ((2:ℝ≥0∞)⁻¹ ^ s) ^ ∑ j, h j := by
    rw [schFactor,ENNReal.inv_pow,← ENNReal.rpow_natCast_mul,mul_comm,ENNReal.rpow_mul_natCast]
  simp_rw [he]
  rw [sch_geometric]
  exact ENNReal.pow_ne_top (tsum_geometric_lt_top.mpr
    (ENNReal.rpow_lt_one (by norm_num : (2:ℝ≥0∞)⁻¹ < 1) hs)).ne

theorem sch_minkowski_tsum {ι κ : Type*} (f : κ → ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∑' i, (∑' k, f k i)^q) ^ schExponent q ≤
      ∑' k, (∑' i, f k i ^ q) ^ schExponent q := by
  classical
  have hr := schExponent_pos hq
  rw [ENNReal.tsum_eq_iSup_sum,ENNReal.iSup_rpow_of_pos hr]
  refine iSup_le fun s => ?_
  have h (i : ι) : Tendsto (fun t : Finset κ => (∑ k ∈ t, f k i)^q) atTop
      (𝓝 ((∑' k, f k i)^q)) :=
    (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp
      (ENNReal.summable (f := fun k => f k i)).hasSum
  have ht := (ENNReal.continuous_rpow_const (y := schExponent q)).continuousAt.tendsto.comp
    (tendsto_finsetSum s (fun i _ => h i))
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  refine (sch_minkowski s t f hq).trans ?_
  refine (Finset.sum_le_sum (fun k _ => ENNReal.rpow_le_rpow
    (ENNReal.sum_le_tsum (f := fun i => f k i ^ q) s) hr.le)).trans ?_
  exact ENNReal.sum_le_tsum _

end
end PolydiscLean

