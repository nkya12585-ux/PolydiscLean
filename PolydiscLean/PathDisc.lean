import PolydiscLean.PathRadius
open MeasureTheory Filter Set
namespace PolydiscLean
noncomputable section
namespace PhaseData
variable (H : PhaseData)

def position (B K i : ℕ) (t : ℝ) (k : ℕ) (z : Torus2) : Fin 2 → ℂ :=
  ![(H.radius B K i t k : ℂ) * boundaryPoint z.1,
    (H.radius B K (2^K-1-i) t k : ℂ) * boundaryPoint z.2]

def pathDisc (B K i : ℕ) (t : ℝ) (k : ℕ) (z : Torus2) (a : Circle1) :=
  H.jump (pathFreq B K i k) (pathFreq B K (2^K-1-i) k)
    (H.radius B K i t (k+1)) (H.radius B K (2^K-1-i) t (k+1)) z a

theorem last_position (B K i : ℕ) (t : ℝ) : H.position B K i t K = treeTorus B K t i := by
  funext z
  rw [position,H.radius_last,H.radius_last]
  rfl

theorem position_continuous (B K i : ℕ) (t : ℝ) (k : ℕ) :
    Continuous (H.position B K i t k) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_const.mul (continuous_boundaryPoint.comp continuous_fst)
  · exact continuous_const.mul (continuous_boundaryPoint.comp continuous_snd)

theorem pathDisc_properties {B K k : ℕ} (hb : 1 ≤ B) (hk : k < K) (i : ℕ)
    (t : ℝ) (z : Torus2) (a : Circle1) :
    DifferentiableOn ℂ (H.pathDisc B K i t k z a) unitDisc ∧
    H.pathDisc B K i t k z a 0 = H.position B K i t k z ∧
    (∀ u, H.pathDisc B K i t k z a (boundaryPoint u) =
      H.position B K i t (k+1) (z + H.shift (pathFreq B K i k) (pathFreq B K (2^K-1-i) k) a u)) ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖H.pathDisc B K i t k z a w 0‖ ≤ treeRadius t (freq B K 0 i) ∧
      ‖H.pathDisc B K i t k z a w 1‖ ≤ treeRadius t (revFreq B K 0 i) := by
  obtain ⟨hd,he,hg⟩ := H.update (pathFreq B K i k) (pathFreq B K (2^K-1-i) k)
    (H.radius B K i t (k+1)) (H.radius B K (2^K-1-i) t (k+1)) z a
  rw [H.radius_step,H.radius_step] at he
  refine ⟨hd,he,hg,fun w hw => ?_⟩
  have hp (j) : 0 < (pathFreq B K j k : ℝ) := by exact_mod_cast path_pos hb K j k
  have hr (j) : 0 ≤ H.radius B K j t (k+1) := (Real.exp_pos _).le
  exact ⟨((phaseMix_pos H.hu (arcRepresentative_mem a)).disc_radius
    (hp i) (hr i) z.1 hw).trans (H.radius_le hb hk i t),
    ((phaseMix_pos H.hv (arcRepresentative_mem a)).disc_radius
      (hp _) (hr _) z.2 hw).trans (H.radius_le hb hk _ t)⟩

theorem pathDisc_law (P : PhaseProfile) {B : ℕ} (hb : 1 ≤ B) (K i k : ℕ)
    (t : ℝ) {f : (Fin 2 → ℂ) → ℝ} (hf : Continuous f) :
    (∫ z, P.angularLaw H B K i (k+1) z * f (H.position B K i t (k+1) z) ∂haar2) =
      ∫ b : Torus2, ∫ z, P.angularLaw H B K i k z *
        P.F (treePhase (pathFreq B K i k) (pathFreq B K (2^K-1-i) k) z + b.1) *
          f (H.pathDisc B K i t k z b.1 (boundaryPoint b.2)) ∂haar2 ∂haar2 := by
  have h := H.transport_average P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k)
    (P.angularLaw_cont H hb K i k) (hf.comp (H.position_continuous B K i t (k+1)))
  refine h.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun b =>
    integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only [Function.comp_apply]
  rw [pathDisc,(H.update _ _ _ _ _ _).2.2] <;> rfl

end PhaseData
end
end PolydiscLean
