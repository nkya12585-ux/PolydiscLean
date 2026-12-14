import PolydiscLean.CollarMeshFinset
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def meshBlock (S : Finset (ℕ × ℤ × ℤ)) : Set ℂ := ⋃ q ∈ S, meshCell q.1 q.2

theorem meshBlock_measurable (S : Finset (ℕ × ℤ × ℤ)) : MeasurableSet (meshBlock S) :=
  MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_meshCell _ _

theorem meshBlock_power {m d : ℕ} (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ)
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) (p : ℝ)
    (S : Finset (ℕ × ℤ × ℤ)) (y : Torus m × Circle1) :
    partialConePower Φ j F p (meshBlock S) y =
      squareEnergy (areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2))
        ((⋃ q ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}).indicator
          (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
            deriv (fun u' => Polynomial.eval u'
              (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
              (Φ (ray y.1 z) j))) ^ (p / 2) := by
  have he : {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshBlock S} =
      ⋃ q ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2} := by
    ext z
    simp only [meshBlock, mem_setOf_eq, mem_iUnion]
    grind
  unfold partialConePower
  rw [he, show compPartialDerivative Φ j F y.1 = _ from
    funext (compPartialDerivative_eq Φ j F y.1)]

def meshRest (n₀ : ℕ) : Set ℂ :=
  {w | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, w ∈ meshCell l ab}

def meshFront (n₀ : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  (Finset.range n₀).biUnion (fun l => (activeMesh l).image (fun ab => (l, ab)))

theorem meshFront_active (n₀ : ℕ) : ∀ q ∈ meshFront n₀, q.2 ∈ activeMesh q.1 := by
  intro q hq
  obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact ha

private lemma iSup_rpow_le {α : Type*} [Nonempty α] (f : α → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    {B : ℝ≥0∞} (hf : ∀ a, f a ^ q ≤ B) : (⨆ a, f a) ^ q ≤ B := by
  by_cases hB : B = ⊤
  · simp [hB]
  · have hf_le : ∀ a, f a ≤ B ^ (1 / q) := by
      intro a
      have hpow := ENNReal.rpow_le_rpow (hf a) (show (0 : ℝ) ≤ 1 / q by positivity)
      have hqinv : q * (1 / q) = 1 := by field_simp [hq.ne']
      rwa [← ENNReal.rpow_mul, hqinv, ENNReal.rpow_one] at hpow
    have hsup : (⨆ a, f a) ≤ B ^ (1 / q) := iSup_le hf_le
    have hpow2 := ENNReal.rpow_le_rpow hsup hq.le
    have hqinv2 : (1 / q) * q = 1 := by field_simp [hq.ne']
    rwa [← ENNReal.rpow_mul, hqinv2, ENNReal.rpow_one] at hpow2
set_option maxHeartbeats 1000000 in
theorem meshRest_bound {m d : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) {p : ℝ} (hp : 0 < p)
    (n₀ : ℕ) {B : ℝ≥0∞}
    (hC : ∀ S : Finset (ℕ × ℤ × ℤ), (∀ q ∈ S, q.2 ∈ activeMesh q.1) →
      (∀ q ∈ S, scaleWidth q.1 ≤ scaleWidth n₀) →
      (∫⁻ y, partialConePower Φ j F p (meshBlock S) y ∂coneProduct m) ≤ B) :
    (∫⁻ y, partialConePower Φ j F p (meshRest n₀) y ∂coneProduct m) ≤ B := by
  let c := 8 * (Real.pi + 1)
  let S_tail : ℕ → Finset (ℕ × ℤ × ℤ) := fun M =>
    (Finset.Ico n₀ M).biUnion (fun l => (activeMesh l).image (fun ab => (l, ab)))
  have hS_sub : ∀ M, ∀ q ∈ S_tail M, q.2 ∈ activeMesh q.1 := by
    intro M q hq
    rcases Finset.mem_biUnion.mp hq with ⟨l, _, hql⟩
    rcases Finset.mem_image.mp hql with ⟨ab, hab, rfl⟩
    exact hab
  have hS_scale : ∀ M, ∀ q ∈ S_tail M, scaleWidth q.1 ≤ scaleWidth n₀ := by
    intro M q hq
    rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
    rcases Finset.mem_image.mp hql with ⟨ab, _, rfl⟩
    have hnl : n₀ ≤ l := (Finset.mem_Ico.mp hl).1
    dsimp [scaleWidth]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnl
  have hS_mono : ∀ ⦃M₁ M₂ : ℕ⦄, M₁ ≤ M₂ → S_tail M₁ ⊆ S_tail M₂ := by
    intro M₁ M₂ hM
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Ico_subset_Ico_right hM)
  let E_inf : Torus m → Set ℂ := fun u =>
    {z ∈ unitDisc | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, Φ (ray u z) j ∈ meshCell l ab}
  let E_M : ℕ → Torus m → Set ℂ := fun M u =>
    ⋃ q ∈ S_tail M, {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q.1 q.2}
  have hE_union : ∀ u, E_inf u = ⋃ M : ℕ, E_M M u := by
    intro u
    ext z
    simp only [E_inf, E_M, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, l, hl, ab, hab, hcell⟩
      refine ⟨l + 1, (l, ab), Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨hl, Nat.lt_succ_self l⟩,
        Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩, hz, hcell⟩
    · rintro ⟨M, q, hq, hz, hcell⟩
      rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
      rcases Finset.mem_image.mp hql with ⟨ab, hab, rfl⟩
      exact ⟨hz, l, (Finset.mem_Ico.mp hl).1, ab, hab, hcell⟩
  have hE_mono : ∀ u, Monotone (fun M => E_M M u) := by
    intro u M₁ M₂ hM z hz
    simp only [E_M, Set.mem_iUnion, Set.mem_setOf_eq] at hz ⊢
    rcases hz with ⟨q, hq, hdz⟩
    exact ⟨q, hS_mono hM hq, hdz⟩
  let g_int : Torus m × Circle1 → ℂ → ℝ≥0∞ := fun y z =>
    ‖deriv (fun w => Φ (ray y.1 w) j) z *
      deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
        (Φ (ray y.1 z) j)‖ₑ ^ 2
  have h_ud_open : IsOpen unitDisc := isOpen_lt continuous_norm continuous_const
  have h_g_meas : ∀ y : Torus m × Circle1, AEMeasurable (g_int y) (areaMeasure.restrict (cone c y.2)) := by
    intro y
    have hd_ray : Differentiable ℂ (ray y.1) :=
      differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
    have hcomp := hd.comp hd_ray.differentiableOn (ray_maps y.1)
    have hproj : Differentiable ℂ (fun x : Fin (d + 1) → ℂ => x j) :=
      differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j
    have hd_j : DifferentiableOn ℂ (fun w => Φ (ray y.1 w) j) unitDisc := by
      simpa only [Function.comp_def] using hproj.comp_differentiableOn hcomp
    have hv_cont : ContinuousOn (fun z => deriv (fun w => Φ (ray y.1 w) j) z) unitDisc :=
      (hd_j.analyticOnNhd h_ud_open).deriv.continuousOn
    have hp_cont : ContinuousOn (fun z => deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) (Φ (ray y.1 z) j)) unitDisc := by
      have h_poly_fn : ∀ z, deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) (Φ (ray y.1 z) j) =
          Polynomial.eval (Φ (ray y.1 z) j)
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (Polynomial.derivative (slicePoly j F))) := by
        intro z
        rw [Polynomial.deriv, Polynomial.derivative_map]
      simp_rw [h_poly_fn]
      have h_cont_sum : ContinuousOn (fun z => ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
          MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) ((Polynomial.derivative (slicePoly j F)).coeff k) *
            (Φ (ray y.1 z) j) ^ k) unitDisc := by
        have hrem_cont : Continuous (j.removeNth (α := fun _ => ℂ)) :=
          continuous_pi (fun k => continuous_apply (j.succAbove k))
        induction (Polynomial.derivative (slicePoly j F)).support using Finset.induction with
        | empty => simpa using continuousOn_const
        | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) ih
          · exact (mvPoly_eval_continuous _).continuousOn.comp
              (hrem_cont.continuousOn.comp hcomp.continuousOn (fun _ _ => Set.mem_univ _)) (fun _ _ => Set.mem_univ _)
          · exact ((continuous_apply j).continuousOn.comp hcomp.continuousOn (fun _ _ => Set.mem_univ _)).pow k
      refine h_cont_sum.congr (fun z _ => ?_)
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      rfl
    have hprod_cont : ContinuousOn (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)) unitDisc := hv_cont.mul hp_cont
    have h_aem_u : AEMeasurable (g_int y) (areaMeasure.restrict unitDisc) :=
      (((hprod_cont.aestronglyMeasurable h_ud_open.measurableSet).aemeasurable).eNorm).pow_const 2
    exact h_aem_u.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ cone c y.2) => hz.1) le_rfl)
  have hE_M_meas : ∀ M u, MeasurableSet (E_M M u) := by
    intro M u
    refine Finset.measurableSet_biUnion _ (fun q₀ _ => ?_)
    have hd_ray : Differentiable ℂ (ray u) := differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
    have hΦ_ray : ContinuousOn (fun z => Φ (ray u z) j) unitDisc :=
      (continuous_apply j).continuousOn.comp (hd.comp hd_ray.differentiableOn (ray_maps u)).continuousOn
        (fun _ _ => Set.mem_univ _)
    have hcont_res : Continuous (unitDisc.domRestrict fun z => Φ (ray u z) j) :=
      continuousOn_iff_continuous_domRestrict.mp hΦ_ray
    have hmeas_res := (measurableSet_meshCell q₀.1 q₀.2).preimage hcont_res.measurable
    have hemb : MeasurableEmbedding (Subtype.val : unitDisc → ℂ) :=
      MeasurableEmbedding.subtype_coe h_ud_open.measurableSet
    have hEeq : {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q₀.1 q₀.2} =
        Subtype.val '' ((unitDisc.domRestrict fun z => Φ (ray u z) j) ⁻¹' meshCell q₀.1 q₀.2) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists, Set.domRestrict_apply]
      constructor
      · intro ⟨hz1, hz2⟩; exact ⟨z, hz1, hz2, rfl⟩
      · rintro ⟨w, hw1, hw2, rfl⟩; exact ⟨hw1, hw2⟩
    rw [hEeq]
    exact hemb.measurableSet_image.mpr hmeas_res
  let F_M : ℕ → Torus m × Circle1 → ℝ≥0∞ := fun M y =>
    squareEnergy (areaMeasure.restrict (cone c y.2))
      ((E_M M y.1).indicator (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j))) ^ (p / 2)
  let F_inf : Torus m × Circle1 → ℝ≥0∞ := fun y =>
    squareEnergy (areaMeasure.restrict (cone c y.2))
      ((E_inf y.1).indicator (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j))) ^ (p / 2)
  have hB_bound : ∀ M : ℕ, ∫⁻ y : Torus m × Circle1, F_M M y ∂coneProduct m ≤ B := by
    intro M
    have h := hC (S_tail M) (hS_sub M) (hS_scale M)
    simp_rw [meshBlock_power] at h
    exact h
  have hF_ind_eq : ∀ (s : Set ℂ) (y : Torus m × Circle1),
      squareEnergy (areaMeasure.restrict (cone c y.2)) (s.indicator (fun z =>
        deriv (fun w => Φ (ray y.1 w) j) z *
          deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
            (Φ (ray y.1 z) j))) =
      ∫⁻ z in cone c y.2, s.indicator (g_int y) z ∂areaMeasure := by
    intro s y
    unfold squareEnergy
    refine lintegral_congr (fun z => ?_)
    by_cases hz : z ∈ s <;> simp [Set.indicator, hz, g_int]
  have h_pt_iSup : ∀ y : Torus m × Circle1, F_inf y ≤ ⨆ M : ℕ, F_M M y := by
    intro y
    have h_sq_eq : ∫⁻ z in cone c y.2, (E_inf y.1).indicator (g_int y) z ∂areaMeasure =
        ⨆ M : ℕ, ∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure := by
      have h_ind_sup : (E_inf y.1).indicator (g_int y) = ⨆ M : ℕ, (E_M M y.1).indicator (g_int y) := by
        ext z
        rw [iSup_apply]
        by_cases hz : z ∈ E_inf y.1
        · rw [Set.indicator_of_mem hz]
          rw [hE_union, Set.mem_iUnion] at hz
          rcases hz with ⟨M₀, hM₀⟩
          refine le_antisymm (le_iSup_of_le M₀ (by rw [Set.indicator_of_mem hM₀])) (iSup_le fun M => ?_)
          by_cases hM : z ∈ E_M M y.1 <;> simp [Set.indicator, hM]
        · rw [Set.indicator_of_notMem hz]
          have hnot_all : ∀ M : ℕ, (E_M M y.1).indicator (g_int y) z = 0 := fun M =>
            Set.indicator_of_notMem (f := g_int y) (fun hM => hz (hE_union y.1 ▸ Set.mem_iUnion.mpr ⟨M, hM⟩))
          simp_rw [hnot_all]
          simp
      rw [h_ind_sup]
      simp_rw [iSup_apply]
      exact lintegral_iSup' (fun M => (h_g_meas y).indicator (hE_M_meas M y.1))
        (ae_of_all _ fun z M₁ M₂ hM => by
          dsimp only
          by_cases h1 : z ∈ E_M M₁ y.1
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hE_mono y.1 hM h1)]
          · rw [Set.indicator_of_notMem h1]; exact bot_le)
    have h_lhs : F_inf y = (∫⁻ z in cone c y.2, (E_inf y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2) := by
      dsimp [F_inf]
      rw [hF_ind_eq]
    have h_rhs : ∀ M : ℕ, F_M M y = (∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2) :=
      fun M => by dsimp [F_M]; rw [hF_ind_eq]
    rw [h_lhs]
    simp_rw [h_rhs, h_sq_eq]
    exact iSup_rpow_le _ (half_pos hp) (fun M => le_iSup (fun M =>
      (∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2)) M)
  have hF_meas : ∀ M : ℕ, Measurable (F_M M) := by
    intro M
    have h := partialConePower_measurable hd j F p (meshBlock_measurable (S_tail M))
    simp_rw [show partialConePower Φ j F p (meshBlock (S_tail M)) = _ from
      funext (meshBlock_power Φ j F p (S_tail M))] at h
    exact h
  unfold partialConePower meshRest
  rw [show compPartialDerivative Φ j F = _ from
    funext fun u => funext (compPartialDerivative_eq Φ j F u)]
  calc
    ∫⁻ y : Torus m × Circle1, F_inf y ∂coneProduct m
      ≤ ∫⁻ y : Torus m × Circle1, ⨆ M : ℕ, F_M M y ∂coneProduct m := lintegral_mono h_pt_iSup
    _ = ⨆ M : ℕ, ∫⁻ y : Torus m × Circle1, F_M M y ∂coneProduct m :=
        lintegral_iSup hF_meas (fun M₁ M₂ hM y => by
          dsimp [F_M]
          rw [hF_ind_eq, hF_ind_eq]
          refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by positivity)
          by_cases h1 : z ∈ E_M M₁ y.1
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hE_mono y.1 hM h1)]
          · rw [Set.indicator_of_notMem h1]; exact bot_le)
    _ ≤ B := iSup_le hB_bound
end
end PolydiscLean
