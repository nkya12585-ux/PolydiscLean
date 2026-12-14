import PolydiscLean.GlueRun
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section
namespace GlueRun

variable (G : GlueRun)

def Quiet (n : ℕ) (x : Torus2) := ∀ m, n < m → x ∉ (G.step m).J

theorem quiet_of_mem {n : ℕ} {x : Torus2} (hx : x ∈ (G.step n).J) : G.Quiet n x :=
  fun _ hm => Set.disjoint_left.mp (G.disjoint hm) hx

theorem quiet_exists (x : Torus2) : ∃ n, G.Quiet n x := by
  by_cases h : ∃ n, x ∈ (G.step n).J
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,G.quiet_of_mem hn⟩
  · exact ⟨0,fun n _ hx => h ⟨n,hx⟩⟩

theorem quiet_le {x : Torus2} {n m : ℕ} (hx : G.Quiet n x) (hm : n ≤ m) :
    dist ((G.step n).u x) ((G.step m).u x) + (G.step m).δ ≤ (G.step n).δ := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have ho := (G.move m).off x (hx _ (by omega))
    rw [dist_comm] at ho
    linarith [(G.move m).budget,dist_triangle ((G.step n).u x)
      ((G.step m).u x) ((G.step (m+1)).u x)]

theorem tol_zero : Tendsto (fun n => (G.step n).δ) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (G.step 0).δ
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (G.step n).tol.le) G.tol_bound

theorem convergence (x : Torus2) : ∃ w, Tendsto (fun n => (G.step n).u x) atTop (𝓝 w) := by
  obtain ⟨n,hn⟩ := G.quiet_exists x
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨N,hN,hδ⟩ := ((eventually_ge_atTop n).and
    (G.tol_zero.eventually (Iio_mem_nhds (half_pos he)))).exists
  change (G.step N).δ < ε/2 at hδ
  have hh (m) (hm : N ≤ m) : dist ((G.step N).u x) ((G.step m).u x) < ε/2 := by
    have hq : G.Quiet N x := fun j hj => hn j (hN.trans_lt hj)
    linarith [G.quiet_le hq hm,(G.step m).tol]
  refine ⟨N,fun i hi j hj => ?_⟩
  have hi' := hh i hi
  rw [dist_comm] at hi'
  exact lt_of_le_of_lt (dist_triangle _ ((G.step N).u x) _) (by linarith [hh j hj])

def W (x : Torus2) := (G.convergence x).choose

theorem tendsto (x : Torus2) : Tendsto (fun n => (G.step n).u x) atTop (𝓝 (G.W x)) :=
  (G.convergence x).choose_spec

theorem close {n : ℕ} {x : Torus2} (hx : G.Quiet n x) :
    dist ((G.step n).u x) (G.W x) ≤ (G.step n).δ := by
  refine le_of_tendsto (tendsto_const_nhds.dist (G.tendsto x)) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (le_add_of_nonneg_right (G.step m).tol.le).trans (G.quiet_le hx hm)

theorem inside (x) : ‖G.W x‖ < 1 := by
  obtain ⟨n,hn⟩ := G.quiet_exists x
  exact ((G.step n).safe x _ (G.close hn)).1.trans_lt (G.step n).rad

theorem measurable : Measurable G.W :=
  measurable_of_tendsto_metrizable (fun n => (G.step n).cont.measurable)
    (tendsto_pi_nhds.mpr G.tendsto)

end GlueRun
end
end PolydiscLean
