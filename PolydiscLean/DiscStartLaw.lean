import PolydiscLean.AngularFlow
open MeasureTheory Set Filter Finset
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

def param (z : ℂ) (i : ℕ) := z / (D.H.radius D.B K i D.t 0:ℂ)

theorem param_small {z : ℂ} (hz : ‖z‖ ≤ 1/4) (i : ℕ) : ‖D.param z i‖ ≤ 1/3 := by
  have hl := D.lower i 0
  have hp : 0 < D.H.radius D.B K i D.t 0 := by linarith
  rw [param,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  linarith

def init (a : Fin 2 → ℂ) (i : ℕ) :=
  startDensity (D.param (a 0) i) (D.param (a 1) (2^K-1-i))

def law (a : Fin 2 → ℂ) (i k : ℕ) := D.P.flow D.H D.B K i (D.init a i) k

variable {a : Fin 2 → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1/4)
include ha

theorem init_cont (i : ℕ) : Continuous (D.init a i) :=
  startDensity_cont ((D.param_small (ha 0) _).trans_lt (by norm_num))
    ((D.param_small (ha 1) _).trans_lt (by norm_num))

theorem law_cont (i k : ℕ) : Continuous (D.law a i k) :=
  D.P.flow_cont D.H D.hb K i (D.init_cont ha i) k

theorem law_mass (i k : ℕ) : ∫ z, D.law a i k z ∂haar2 = 1 :=
  (D.P.flow_mass D.H D.hb K i (D.init_cont ha i) k).trans
    (startDensity_mass ((D.param_small (ha 0) _).trans_lt (by norm_num))
      ((D.param_small (ha 1) _).trans_lt (by norm_num)))

theorem law_bounds (i k : ℕ) (z : Torus2) :
    D.law a i k z ∈ Icc (1/4 * D.P.angularLaw D.H D.B K i k z)
      (4 * D.P.angularLaw D.H D.B K i k z) :=
  D.P.flow_bounds D.H D.hb K i (D.init_cont ha i)
    (startDensity_bound (D.param_small (ha 0) _) (D.param_small (ha 1) _)) k z

theorem law_nonneg (i k : ℕ) (z : Torus2) : 0 ≤ D.law a i k z :=
  (mul_nonneg (by norm_num) ((D.P.angularLaw_prob D.H D.hb K i k).2 z)).trans
    (D.law_bounds ha i k z).1

end DiscProcess
end
end PolydiscLean
