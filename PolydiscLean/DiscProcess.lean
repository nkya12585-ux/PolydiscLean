import PolydiscLean.PathDisc
open MeasureTheory Set Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

structure DiscProcess (K : ℕ) where
  P : PhaseProfile
  H : PhaseData
  B : ℕ
  t : ℝ
  χ : C((Fin 2 → ℂ),ℝ)
  hb : 1 ≤ B
  ht : 0 < t
  lower : ∀ i k, 3/4 < H.radius B K i t k
  area : haar2.real (P.omegaSet B K) ≤ 16 / (K+4:ℝ)
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ strictTent (P.omegaSet B K)
  cutoff : ∀ w, χ w ∈ Icc (0:ℝ) 1
  mass : 89/100 ≤ P.terminalMean H B K t χ
  embedding : ∀ Q : MvPolynomial (Fin 2) ℂ,
    P.terminalMean H B K t (fun w => ‖MvPolynomial.eval w Q‖^2) ≤
      (2*(fourierConstant+1)+1/100) * (polyHardy 2 (fun w => MvPolynomial.eval w Q)).toReal

theorem discProcess_exists (K : ℕ) : Nonempty (DiscProcess K) := by
  obtain ⟨P,t,ht,ht',hf⟩ := prop_finite K
  obtain ⟨H,h⟩ := P.eq_close K
  obtain ⟨L,hL⟩ := tree_cutoff_exists ht K
  obtain ⟨B,⟨hb,hb'⟩,hc,hlo,hs⟩ := (((eventually_ge_atTop (2*P.D+2)).and
    (eventually_gt_atTop (4*L))).and (h.and ((H.radius_lower K ht ht').and hf))).exists
  obtain ⟨_,harea,_,_,hd,hv,hm,_⟩ := hs
  obtain ⟨χ,hχ,hcmp,hsupp,hcut⟩ := tent_cutoff hd hv
  have hb1 : 1 ≤ B := by omega
  exact ⟨⟨P,H,B,t,χ,hb1,ht,hlo,harea,hcmp,hsupp,hcut,
    P.terminal_cutoff H hb1 t hc hcut hχ hm,P.terminal_embedding H hb hb' ht hL hc⟩⟩

namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

include D
theorem common_radius : ∃ ρ : ℝ, ρ < 1 ∧
    ∀ i < 2^K, ∀ k ≤ K, D.H.radius D.B K i D.t k ≤ ρ := by
  let f := fun i => treeRadius D.t (freq D.B K 0 i)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range (2^K)) f
    ⟨0,Finset.mem_range.mpr (by positivity)⟩
  have hp : 0 < freq D.B K 0 j := pow_pos D.hb _
  exact ⟨f j,(treeRadius_range D.ht hp).2,fun i hi k hk =>
    (D.H.radius_le D.hb hk i D.t).trans (hmax i (Finset.mem_range.mpr hi))⟩

theorem cutoff_axes {w : Fin 2 → ℂ} (hw : ∃ i, w i = 0) : D.χ w = 0 := by
  by_contra h
  obtain ⟨i,hi⟩ := hw
  have h0 := (strictTent_interior (D.support (subset_closure (show w ∈ Function.support D.χ from h))) i).1
  simp [hi] at h0

end DiscProcess
end
end PolydiscLean
