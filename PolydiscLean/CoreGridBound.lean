import PolydiscLean.CoreMeshPeak

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def CoreGridBound {d : ℕ} (μ : Measure (Fin (d+1) → ℂ)) (p : ℝ)
    (j : Fin (d+1)) (F : MvPolynomial (Fin (d+1)) ℂ)
    (S : Finset (ℕ × ℤ × ℤ)) (B : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (q : Fin N → ℕ × ℤ × ℤ), (∀ i, q i ∈ S) → N ≤ S.card →
    ∀ (L k : ℕ) (P : Fin N → Fin k → MvPolynomial (Fin d) ℂ),
    (∀ i v, ∑ a, ‖MvPolynomial.eval v (P i a)‖ ^ 2 =
      ∫ z in Metric.ball (cellCenter (q i)) (scaleWidth (q i).1 / 8),
        ‖deriv (fun u => ((slicePoly j F).map (MvPolynomial.eval v)).eval u) z‖ ^ 2
          ∂areaMeasure) →
    vectorPower μ p (fun w (a : Fin (N*k)) =>
      let i := (finProdFinEquiv.symm a : Fin N × Fin k)
      polynomialWindowPeak j (cellArcAngle (q i.1)) (scaleWidth (q i.1).1) L
        (P i.1 i.2) w) ≤ B

theorem core_grid_eventually {d : ℕ} (μ : Measure (Fin (d+1) → ℂ)) [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) {Q : ℕ → MvPolynomial (Fin (d+1)) ℂ}
    (hnull : LocallyNullPolynomials Q) (j : Fin (d+1)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (S : Finset (ℕ × ℤ × ℤ))
    (hS : ∀ q ∈ S, q.2 ∈ activeMesh q.1) {B : ℝ≥0∞} (hB : 0 < B) :
    ∀ᶠ n in atTop, CoreGridBound (μ.restrict (polydiscCore (d+1) ρ)) p j (Q n) S B := by
  let ν := μ.restrict (polydiscCore (d+1) ρ)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((S.card : ℝ) * ε ^ 2) ^ (p/2) *
      ν univ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((S.card : ℝ) * ε ^ 2) ^ (p/2)) :=
      ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (by fun_prop))
    simpa [ENNReal.zero_rpow_of_pos (half_pos hp)] using
      ENNReal.Tendsto.mul_const ((hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) (Or.inr (measure_ne_top ν univ))
  obtain ⟨ε,hε,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ENNReal.tendsto_nhds_zero.mp ht B hB)).exists
  have hcell := fun q hq => mesh_cell_peak_small hnull j hρ0 hρ1 q (hS q hq)
    (show 0 < ε from hε)
  filter_upwards [S.eventually_all.mpr hcell] with n hn
  intro N q hq hcard L k P hP
  unfold vectorPower
  refine le_trans ?_ he
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_polydiscCore _ _)] with w hw
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (half_pos hp).le
  unfold variance
  let e : Fin N × Fin k ≃ Fin (N*k) := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.symm_apply_apply]
  refine le_trans (Finset.sum_le_sum (fun i _ => hn (q i) (hq i) w hw L k (P i) (hP i))) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

end
end PolydiscLean
