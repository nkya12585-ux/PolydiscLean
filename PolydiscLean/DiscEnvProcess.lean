import PolydiscLean.DiscPolyJensen
open MeasureTheory Set Metric Finset
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

theorem radius_exists : ∃ ρ : ℝ, ρ < 1 ∧ D.RadiusBound ρ := by
  let r := fun i => treeRadius D.t (freq D.B K 0 i)
  obtain ⟨i,_,hi⟩ := exists_max_image (range (2^K)) r (nonempty_range_iff.mpr (by positivity))
  exact ⟨r i,(treeRadius_range D.ht (pow_pos (show 0 < D.B from D.hb) _)).2,
    fun j hj k hk => (D.H.radius_le D.hb hk j D.t).trans (hi j (mem_range.mpr hj))⟩

theorem tree_bound {ρ : ℝ} (hr : D.RadiusBound ρ) {i : ℕ} (hi : i < 2^K) (z : Torus2) :
    ‖treeTorus D.B K D.t i z‖ ≤ ρ := by
  have h (j) (hj : j < 2^K) (x : Circle1) :
      ‖(D.H.radius D.B K j D.t K : ℂ) * boundaryPoint x‖ ≤ ρ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [D.lower j K]),
      norm_boundaryPoint,mul_one]
    exact hr j hj K le_rfl
  rw [← D.H.last_position]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h i hi z.1))).mpr fun j => ?_
  fin_cases j
  · exact h i hi z.1
  · exact h (2^K-1-i) (by omega) z.2

theorem mean_mono {ρ : ℝ} (hr : D.RadiusBound ρ) {a : DiscPoint} (ha : ∀ j, ‖a j‖ ≤ 1/4)
    {f g : DiscPoint → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w, ‖w‖ ≤ ρ → f w ≤ g w) : D.mean a f ≤ D.mean a g := by
  unfold mean
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  have ht := treeTorus_continuous D.B K D.t i
  exact integral_mono (compact_integrable ((D.law_cont ha i K).mul (hf.comp ht)))
    (compact_integrable ((D.law_cont ha i K).mul (hg.comp ht))) fun z =>
      mul_le_mul_of_nonneg_left (h _ (D.tree_bound hr (mem_range.mp hi) z)) (D.law_nonneg ha i K z)

theorem env_le_mean {ρ R : ℝ} (hr : D.RadiusBound ρ) (hr' : ρ < R)
    {a : DiscPoint} (ha : ∀ j, ‖a j‖ ≤ 1/4) {F : DiscPoint → ℝ} (hf : Continuous F) :
    discEnv R F a ≤ D.mean a F := by
  have hlo : 3/4 < ρ := (D.lower 0 K).trans_le (hr 0 (by positivity) K le_rfl)
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hr'
  obtain ⟨g,hg,he⟩ := discEnv_extend hσ' (by linarith) hf
  have hj := discPoly_jensen hσ hg fun _ => discEnv_poly hσ' hf hg he
  rw [← he a ((pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j => by linarith [ha j])]
  refine (D.mean_jensen ha hr hg hj).trans (D.mean_mono hr ha hg hf fun w hw => ?_)
  rw [he w (hw.trans hσ.le)]
  exact csInf_le (discValues_bdd hf R w) (discValues_self (hw.trans_lt hr'))

end DiscProcess
end
end PolydiscLean
