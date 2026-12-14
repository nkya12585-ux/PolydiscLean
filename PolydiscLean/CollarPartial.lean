import PolydiscLean.MeshExhaustion
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem mesh_split_power {m d : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) {p : ℝ} (hp : 0 < p)
    (n : ℕ) :
    (∫⁻ y, partialConePower Φ j F p univ y ∂coneProduct m) ≤
      (2 : ℝ≥0∞) ^ (p / 2) *
        ((∫⁻ y, partialConePower Φ j F p (meshBlock (meshFront n)) y ∂coneProduct m) +
         (∫⁻ y, partialConePower Φ j F p (meshRest n) y ∂coneProduct m)) := by
  classical
  let A := meshBlock (meshFront n)
  have ha := meshBlock_measurable (meshFront n)
  have hcov (w : ℂ) (hw : w ∈ unitDisc) : w ∈ A ∨ w ∈ meshRest n := by
    obtain ⟨l,ab,hab,h⟩ := mem_activeMesh_exists hw
    by_cases hl : n ≤ l
    · exact Or.inr ⟨l,hl,ab,hab,h⟩
    · exact Or.inl (mem_iUnion.mpr ⟨(l,ab), mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr
        ⟨l, Finset.mem_range.mpr (lt_of_not_ge hl), Finset.mem_image.mpr ⟨ab,hab,rfl⟩⟩, h⟩⟩)
  have h2 : (2 : ℝ≥0∞) ^ (p / 2) ≠ ∞ := by finiteness
  rw [← lintegral_add_left' (partialConePower_measurable hd j F p ha).aemeasurable,
      ← lintegral_const_mul' _ _ h2]
  apply lintegral_mono
  intro y
  let M := fun U : Set ℂ => fun z : ℂ =>
    ‖({z ∈ unitDisc | Φ (ray y.1 z) j ∈ U}.indicator (compPartialDerivative Φ j F y.1)) z‖ₑ ^ 2
  let D := areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2)
  have hsum : (∫⁻ z, M univ z ∂D) ≤ (∫⁻ z, M A z ∂D) + ∫⁻ z, M (meshRest n) z ∂D := by
    have hm : AEMeasurable (M A) D :=
      ((compPartialDerivative_masked_measurable hd j F y.1 ha).eNorm.pow_const 2).aemeasurable
    rw [← lintegral_add_left' hm]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ unitDisc
    · rcases hcov _ (hΦ (ray_maps y.1 hz) j) with h|h
      · simp [M, hz, h]
      · simp [M, hz, h]
    · simp [M, hz]
  exact (ENNReal.rpow_le_rpow hsum (half_pos hp).le).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (half_pos hp).le)

set_option maxHeartbeats 900000 in
theorem collar_partial_eventually {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K H : ℝ≥0∞, K ≠ ∞ ∧ H ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    oneCoordinateTestPowerConstantTotal μ p 1 ≠ ∞ →
    ∀ b : ℝ, 0 ≤ b → b < 1 →
    ∀ Q : ℕ → MvPolynomial (Fin (d+1)) ℂ, LocallyNullPolynomials Q →
    ∀ B : ℝ≥0∞, B ≠ ∞ → (∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ j : Fin (d+1), ∀ᶠ n in atTop,
      (∫⁻ y, partialConePower Φ j (Q n) p univ y ∂coneProduct m) ≤
        K * oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d+1) b)) p 1 * B +
        H * ε := by
  obtain ⟨C,D,E,hC,hD,hE,hfin⟩ := collar_mesh_finset (d := d) hp
  let U := (2 : ℝ≥0∞) ^ (p/2)
  have hU : U ≠ ∞ := by unfold U; finiteness
  refine ⟨U * (C+C), U * (D+1), ENNReal.mul_ne_top hU (by finiteness),
    ENNReal.mul_ne_top hU (by finiteness), ?_⟩
  intro m Φ hd hΦ W σ hσ ht μ hA b hb0 hb Q hQ B hB hQb ε hε j
  obtain ⟨_,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  let A := oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d+1) b)) p 1
  let a := oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCore (d+1) b)) p
  let r : ℝ := min (1 / 2) (p / 2)
  let L : ℕ := ⌈2 / r⌉₊ + 1
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hL : 1 < (L : ℝ) * r := by
    have h₁ := Nat.le_ceil (2 / r)
    have h₂ : 2 / r + 1 ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hr.le
    have h₄ : (2 / r + 1) * r = 2 + r := by field_simp [hr.ne']
    linarith
  let q : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(↑L * r - 1)))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (windowTail_geometric_ratio hL).2
  let T := fun n => ∑' k : ℕ, q ^ k * a (min ((2:ℝ)^k * scaleWidth n) 1) ^ (r / p)
  have ht0 : Tendsto T atTop (𝓝 0) :=
    core_peak_tail_zero μ hμ hp hA hb hq (div_pos hr hp)
  have hpower : Tendsto (fun n => T n ^ (p / r)) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := p / r)).tendsto (0 : ℝ≥0∞)).comp ht0
    change Tendsto (fun n => T n ^ (p / r)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (p / r))) at h
    rwa [ENNReal.zero_rpow_of_pos (div_pos hp hr)] at h
  have hlimB : Tendsto (fun n => E * T n ^ (p / r) * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hpower (Or.inr hE)) (Or.inr hB)
  obtain ⟨l,hl⟩ := (ENNReal.tendsto_nhds_zero.mp hlimB ε hε).exists
  have H := hfin hd hΦ hσ ht hμ j hA b
  filter_upwards [core_grid_eventually μ hp hQ j hb0 hb (meshFront l) (meshFront_active l) hε]
    with n hn
  have hh : (∫⁻ y, partialConePower Φ j (Q n) p (meshBlock (meshFront l)) y ∂coneProduct m)
      ≤ C*A*B + D*ε := by
    simp_rw [meshBlock_power]
    exact (H _ (meshFront_active l) 1 zero_lt_one le_rfl (fun _ _ => scaleWidth_le_one _)
      (Q n) ε hn).trans (add_le_add (mul_le_mul' le_rfl (hQb n)) (min_le_left _ _))
  have ht' : (∫⁻ y, partialConePower Φ j (Q n) p (meshRest l) y ∂coneProduct m)
      ≤ C*A*B + ε := by
    apply meshRest_bound hd hΦ j (Q n) hp l
    intro S hS hs
    simp_rw [meshBlock_power]
    have htop : CoreGridBound (μ.restrict (polydiscCore (d+1) b)) p j (Q n) S ∞ :=
      fun _ _ _ _ _ _ _ _ => le_top
    exact (H S hS _ (scaleWidth_pos l) (scaleWidth_le_one l) hs (Q n) ∞ htop).trans
      (add_le_add (mul_le_mul' le_rfl (hQb n))
        ((min_le_right _ _).trans ((mul_le_mul' le_rfl (hQb n)).trans hl)))
  refine (mesh_split_power hd hΦ j (Q n) hp l).trans
    ((mul_le_mul' (le_refl U) (add_le_add hh ht')).trans_eq ?_)
  change U * _ = U * (C+C) * A * B + U * (D+1) * ε
  ring

end
end PolydiscLean
