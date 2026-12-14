import PolydiscLean.ConeSigns
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}

def squareEnergy (μ : Measure α) (f : α → ℂ) :=
  ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ

theorem lp_energy {f : α → ℂ} (h : MemLp f 2 μ) :
    ENNReal.ofReal (‖h.toLp f‖^2) = squareEnergy μ f := by
  have e : eLpNorm f 2 μ = (squareEnergy μ f) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable]
    norm_num [squareEnergy,ENNReal.rpow_two]
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal h.eLpNorm_ne_top,e,← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

theorem lp_walk_ae (f : ι → α → ℂ) (h : ∀ i, MemLp (f i) 2 μ) (s : ι → Bool) :
    (fun z => walk (fun i => f i z) s) =ᵐ[μ] ⇑(walk (fun i => (h i).toLp (f i)) s) := by
  classical
  symm
  unfold walk
  have hs : ∀ i, (⇑(signed (fun i => (h i).toLp (f i)) s i) : α → ℂ)
      =ᵐ[μ] fun z => signed (fun j => f j z) s i := by
    intro i
    unfold signed
    split
    · exact (h i).coeFn_toLp
    · exact (Lp.coeFn_neg _).trans ((h i).coeFn_toLp.neg)
  suffices q : ∀ S : Finset ι, (⇑(∑ i ∈ S, signed (fun i => (h i).toLp (f i)) s i) : α → ℂ) =ᵐ[μ]
      fun z => ∑ i ∈ S, signed (fun j => f j z) s i from q univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Lp.coeFn_zero _ _ _
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (Lp.coeFn_add _ _).trans ((hs a).add ih)
variable [DecidableEq ι]
theorem l2_kh (f : ι → α → ℂ) (h : ∀ i, MemLp (f i) 2 μ)
    {p : ℝ} (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * (∑ i, squareEnergy μ (f i)) ^ (p/2) ≤
      khLow p * ∑ s, squareEnergy μ (fun z => walk (fun i => f i z) s) ^ (p/2) ∧
    ∑ s, squareEnergy μ (fun z => walk (fun i => f i z) s) ^ (p/2) ≤
      khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * (∑ i, squareEnergy μ (f i)) ^ (p/2) := by
  classical
  let : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  let x := fun i => (h i).toLp (f i)
  have e : ENNReal.ofReal (variance x) = ∑ i, squareEnergy μ (f i) := by
    unfold variance
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact sum_congr rfl fun i _ => lp_energy (h i)
  have b (s : ι → Bool) : ‖walk x s‖ₑ ^ p =
      squareEnergy μ (fun z => walk (fun i => f i z) s) ^ (p/2) := by
    let v := walk x s
    have hv : (Lp.memLp v).toLp (v : α → ℂ) = v := Lp.toLp_coeFn v _
    have k := lp_energy (Lp.memLp v)
    rw [hv,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at k
    have q : squareEnergy μ (v : α → ℂ) =
        squareEnergy μ (fun z => walk (fun i => f i z) s) := by
      apply lintegral_congr_ae
      filter_upwards [(lp_walk_ae f h s).symm] with z hz
      rw [hz]
    rw [← q,← k,← ENNReal.rpow_two,← ENNReal.rpow_mul,show (2:ℝ)*(p/2)=p by ring]
  simpa only [e,b] using kh_extended x p hp n hn
end
end PolydiscLean
