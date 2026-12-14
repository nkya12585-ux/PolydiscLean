import PolydiscLean.DiscVectorsConvex
import Mathlib.Analysis.LocallyConvex.Separation
open MeasureTheory Set Metric Finset
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K) {a : DiscPoint} (ha : ∀ j, ‖a j‖ ≤ 1/4)
    {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
include ha

theorem mean_linear (hf : ∀ i, Continuous (F i)) (L : (ι → ℝ) →L[ℝ] ℝ) :
    D.mean a (fun w => L (fun i => F i w)) = L (fun i => D.mean a (F i)) := by
  let v := fun j z i => D.law a j K z * F i (treeTorus D.B K D.t j z)
  have hi (j) : Integrable (v j) haar2 := Continuous.integrable_of_hasCompactSupport (continuous_pi fun i =>
    (D.law_cont ha j K).mul ((hf i).comp (treeTorus_continuous _ _ _ _))) (HasCompactSupport.of_compactSpace _)
  have he (j z) : D.law a j K z * L (fun i => F i (treeTorus D.B K D.t j z)) = L (v j z) :=
    (map_smul L (D.law a j K z) (fun i => F i (treeTorus D.B K D.t j z))).symm
  unfold mean
  simp_rw [he,fun j => discLinear_integral L (hi j)]
  rw [← map_sum,← smul_eq_mul,← map_smul]
  congr 1
  funext i
  simp [Pi.smul_apply,smul_eq_mul,sum_apply,v]

theorem mean_closure (hf : ∀ i, Continuous (F i)) {ρ R : ℝ} (hr : D.RadiusBound ρ)
    (hr' : ρ < R) : (fun i => D.mean a (F i)) ∈ closure (discVectors R a F) := by
  by_contra hn
  obtain ⟨L,b,hl,hb⟩ := geometric_hahn_banach_point_closed (discVectors_convex hf R a)
    isClosed_closure hn
  let G := fun w => L (fun i => F i w)
  have hc : Continuous G := L.continuous.comp (continuous_pi hf)
  have hg : discEnv R G a < b :=
    (D.env_le_mean hr hr' ha hc).trans_lt ((D.mean_linear ha hf L).trans_lt hl)
  have hlo := (D.lower 0 K).trans_le (hr 0 (by positivity) K le_rfl)
  have hna : ‖a‖ < R := (pi_norm_lt_iff (by linarith : 0 < R)).mpr
    fun j => by linarith [ha j]
  obtain ⟨_,⟨p,hp,rfl⟩,hv⟩ := exists_lt_of_csInf_lt
    (show (discValues R G a).Nonempty from ⟨_,discValues_self hna⟩) hg
  have hi : Integrable (fun x i => F i (p (boundaryPoint x))) haar1 :=
    Continuous.integrable_of_hasCompactSupport (continuous_pi fun i => (hf i).comp
      (hp.1.diff.continuous.comp continuous_boundaryPoint)) (HasCompactSupport.of_compactSpace _)
  have eq : discMean G p = L (fun i => discMean (F i) p) := discLinear_integral L hi
  change discMean G p < b at hv
  rw [eq] at hv
  exact hv.not_ge (hb _ (subset_closure (show (fun i => discMean (F i) p) ∈
    discVectors R a F from ⟨p,hp,rfl⟩))).le

end DiscProcess
end
end PolydiscLean

