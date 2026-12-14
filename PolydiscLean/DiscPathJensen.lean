import PolydiscLean.DiscStepBound
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

def RadiusBound (ρ : ℝ) :=
  ∀ i < 2^K, ∀ k ≤ K, D.H.radius D.B K i D.t k ≤ ρ

theorem path_bound {ρ : ℝ} (hr : D.RadiusBound ρ) {i k : ℕ} (hi : i < 2^K) (hk : k < K)
    (z : Torus2) (a : Circle1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖D.H.pathDisc D.B K i D.t k z a w‖ ≤ ρ := by
  have hu := (D.H.pathDisc_properties D.hb hk i D.t z a).2.2.2 w hw
  have h₁ := hr i hi K le_rfl
  have h₂ := hr (2^K-1-i) (by omega) K le_rfl
  rw [D.H.radius_last] at h₁ h₂
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hu.1.trans h₁))).mpr fun j => ?_
  fin_cases j
  · exact hu.1.trans h₁
  · exact hu.2.trans h₂

theorem path_jensen {ρ : ℝ} (hr : D.RadiusBound ρ) {g : DiscPoint → ℝ} (h : DiscJensen ρ g)
    {i k : ℕ} (hi : i < 2^K) (hk : k < K) (z : Torus2) (a : Circle1) :
    g (D.H.position D.B K i D.t k z) ≤
      ∫ u, g (D.H.position D.B K i D.t (k+1)
        (z + D.H.shift (pathFreq D.B K i k) (pathFreq D.B K (2^K-1-i) k) a u)) ∂haar1 := by
  obtain ⟨hd,he,hg,_⟩ := D.H.pathDisc_properties D.hb hk i D.t z a
  have hh := h _ hd (D.path_bound hr hi hk z a) (D.H.jump_ae _ _ _ _ _ _)
  simp_rw [he,hg] at hh
  exact hh

end DiscProcess
end
end PolydiscLean
