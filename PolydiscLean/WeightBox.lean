import PolydiscLean.PathPeriod
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem arc_length (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    haar1.real (expandedArc a x 1) = x := by
  have hv : (volume : Measure Circle1) = haar1 := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle :
      (volume : Measure Circle1) = ENNReal.ofReal 1 • haar1)
  rw [measureReal_def,expandedArc_ball a hx',← hv,AddCircle.volume_closedBall,
    show 2 * (x / 2) = x by ring,min_eq_right hx',ENNReal.toReal_ofReal hx]

namespace PhaseProfile
variable (P : PhaseProfile)

theorem rest_box {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i h : ℕ) (hh : h ≤ K)
    (a b x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : h < K → 1 ≤ x * (pathFreq B K i h : ℝ) ∨
      1 ≤ y * (pathFreq B K (2^K-1-i) h : ℝ)) :
    (∫ z in expandedArc a x 1 ×ˢ expandedArc b y 1, P.rest B K i h z ∂haar2) ≤ 2*x*y := by
  rw [haar2,← Measure.prod_restrict]
  have hf := (P.rest_cont B K i h).integrable_of_hasCompactSupport
    (μ := (haar1.restrict (expandedArc a x 1)).prod (haar1.restrict (expandedArc b y 1)))
    (HasCompactSupport.of_compactSpace _)
  rcases hh.eq_or_lt with rfl|hl
  · rw [integral_prod _ hf]
    simp only [rest,Ico_self,prod_empty,setIntegral_const,smul_eq_mul,
      arc_length a hx hx',arc_length b hy hy']
    nlinarith
  rcases hw hl with h0|h1
  · rw [integral_prod_symm _ hf]
    refine (integral_mono hf.integral_prod_right (integrable_const (2*x))
      (P.rest_arc0 hb K i h a x hx' h0)).trans ?_
    rw [setIntegral_const,smul_eq_mul,arc_length b hy hy',mul_comm]
  · rw [integral_prod _ hf]
    refine (integral_mono hf.integral_prod_left (integrable_const (2*y))
      (P.rest_arc1 hb K i h b y hy' h1)).trans ?_
    rw [setIntegral_const,smul_eq_mul,arc_length a hx hx']
    exact le_of_eq (by ring)

theorem weight_box {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i h : ℕ) (hh : h ≤ K)
    (a b x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hw : h < K → 1 ≤ x * (pathFreq B K i h : ℝ) ∨
      1 ≤ y * (pathFreq B K (2^K-1-i) h : ℝ)) :
    (∫ z in expandedArc a x 1 ×ˢ expandedArc b y 1, ‖weight B K i P.c z‖ ∂haar2) ≤
      2^h*(2*x*y) := by
  have hc : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
  refine le_trans (b := ∫ z in expandedArc a x 1 ×ˢ expandedArc b y 1,
    2^h * P.rest B K i h z ∂haar2) ?_ ?_
  · refine integral_mono (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (P.rest_cont _ _ _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun z => ?_
    rw [P.path_product,← prod_range_mul_prod_Ico _ hh]
    apply mul_le_mul_of_nonneg_right _ (P.rest_nn _ _ _ _ _)
    clear hw hh
    induction h with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,pow_succ]
      exact mul_le_mul ih (P.bounds _).2 (P.bounds _).1 (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (P.rest_box hb K i h hh a b x y hx hx' hy hy' hw) (by positivity)

end PhaseProfile
end
end PolydiscLean

