import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Set
open scoped Topology

namespace PolydiscLean
noncomputable section

def windowTail (q : ℝ) (A : ℝ → ℝ) (r s : ℝ) : ℝ :=
  ∑' k : ℕ, q^k * A (min ((2:ℝ)^k*s) 1)^r

theorem windowTail_tendsto_zero {q r : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r)
    {A : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s ∈ Ioc (0:ℝ) 1, 0 ≤ A s ∧ A s ≤ M)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 0)) :
    Tendsto (windowTail q A r) (𝓝[>] 0) (𝓝 0) := by
  have hsum := (summable_geometric_of_lt_one hq hq1).mul_right (M^r)
  have hm (k : ℕ) : Tendsto (fun s : ℝ => min ((2:ℝ)^k*s) 1) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun s : ℝ => min ((2:ℝ)^k*s) 1) := by fun_prop
      have e := h.continuousAt (x := (0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using e
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      change 0 < min ((2:ℝ)^k*s) 1
      exact lt_min (by positivity) (by norm_num)
  have term (k : ℕ) : Tendsto (fun s => q^k * A (min ((2:ℝ)^k*s) 1)^r)
      (𝓝[>] 0) (𝓝 ((fun _ : ℕ => (0:ℝ)) k)) := by
    have p : Continuous (fun x : ℝ => x^r) := continuous_id.rpow_const (fun _ => Or.inr hr.le)
    have e := (p.continuousAt (x := (0:ℝ))).tendsto.comp (hA.comp (hm k))
    simpa [Real.zero_rpow hr.ne'] using (tendsto_const_nhds (x := q^k) (f := 𝓝[>] (0:ℝ))).mul e
  unfold windowTail
  have h := tendsto_tsum_of_dominated_convergence hsum term (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    intro k
    change 0 < s at hs
    have hdom := hb (min ((2:ℝ)^k*s) 1) ⟨lt_min (by positivity) (by norm_num),min_le_right _ _⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hq _) (Real.rpow_nonneg hdom.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdom.1 hdom.2 hr.le) (by positivity))
  simpa using h

theorem windowTail_le_geometric {q r s : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hr : 0 < r) (hs : 0 < s) {A : ℝ → ℝ} {M : ℝ}
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ A x ∧ A x ≤ M) :
    windowTail q A r s ≤ (1-q)⁻¹ * M^r := by
  let f := fun k : ℕ => q^k * A (min ((2:ℝ)^k*s) 1)^r
  let g := fun k : ℕ => q^k * M^r
  have hsumm : Summable g := (summable_geometric_of_lt_one hq hq1).mul_right _
  have le (k : ℕ) : 0 ≤ f k ∧ f k ≤ g k := by
    have h := hb _ (show min ((2:ℝ)^k*s) 1 ∈ Ioc (0:ℝ) 1 from
      ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩)
    exact ⟨mul_nonneg (pow_nonneg hq _) (Real.rpow_nonneg h.1 _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.1 h.2 hr.le) (pow_nonneg hq _)⟩
  have H := Summable.of_nonneg_of_le (fun k => (le k).1) (fun k => (le k).2) hsumm
  have e := H.tsum_le_tsum (fun k => (le k).2) hsumm
  change windowTail q A r s ≤ ∑' k, q^k * M^r at e
  rwa [tsum_mul_right,tsum_geometric_of_lt_one hq hq1] at e

theorem windowTail_geometric_ratio {r : ℝ} {L : ℕ} (h : 1 < (L:ℝ)*r) :
    0 ≤ (2:ℝ)^(-(L*r-1)) ∧ (2:ℝ)^(-(L*r-1)) < 1 :=
  ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

end
end PolydiscLean
