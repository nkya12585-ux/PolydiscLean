import PolydiscLean.PathMargin
open MeasureTheory Set AddCircle
namespace PolydiscLean
noncomputable section

def strictArcWindow (a : Circle1) (s : ℝ) :=
  (fun x : Circle1 × ℝ => (x.2 : ℂ) * boundaryPoint x.1) ''
    (Metric.ball a (s/2) ×ˢ Ioo (1-s) 1)

theorem strictArcWindow_open (a : Circle1) {s : ℝ} (hs : s < 1) :
    IsOpen (strictArcWindow a s) := by
  let f := fun x : Circle1 × ℝ => (x.2 : ℂ) * boundaryPoint x.1
  let A := Metric.ball a (s/2)
  have hc : IsCompact (f '' (Aᶜ ×ˢ Icc 0 1)) :=
    (Metric.isOpen_ball.isClosed_compl.isCompact.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_boundaryPoint.comp continuous_fst))
  have he : strictArcWindow a s =
      (fun z : ℂ => ‖z‖) ⁻¹' Ioo (1-s) 1 ∩ (f '' (Aᶜ ×ˢ Icc 0 1))ᶜ := by
    have hn (u : Circle1) (r : ℝ) (hr : 0 ≤ r) : ‖f (u,r)‖ = r := by
      change ‖(r : ℂ) * boundaryPoint u‖ = _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
        show ‖boundaryPoint u‖ = 1 from Circle.norm_coe _,mul_one]
    ext z
    constructor
    · rintro ⟨⟨u,r⟩,⟨hu,hr⟩,rfl⟩
      change u ∈ A at hu
      change r ∈ Ioo (1-s) 1 at hr
      have hr0 := (sub_pos.mpr hs).trans hr.1
      change f (u,r) ∈ _
      refine ⟨show ‖f (u,r)‖ ∈ Ioo (1-s) 1 by rwa [hn u r hr0.le],?_⟩
      rintro ⟨⟨v,q⟩,⟨hv,hq⟩,he⟩
      have heq := congrArg norm he
      rw [hn v q hq.1,hn u r hr0.le] at heq
      subst q
      have huv : v = u := by
        apply injective_toCircle one_ne_zero
        apply Subtype.ext
        have h := mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr0.ne')
          (show (r:ℂ) * boundaryPoint v = (r:ℂ) * boundaryPoint u from he)
        simpa only [boundaryPoint,fourier_one] using h
      exact hv (huv.symm ▸ hu)
    · rintro ⟨hr,h⟩
      change ‖z‖ ∈ Ioo (1-s) 1 at hr
      refine ⟨((discAngle z : Circle1),‖z‖),⟨?_,hr⟩,disc_polar_reconstruction z⟩
      by_contra hn'
      exact h ⟨((discAngle z : Circle1),‖z‖),⟨hn',norm_nonneg _,hr.2.le⟩,
        disc_polar_reconstruction z⟩
  rw [he]
  exact (isOpen_Ioo.preimage continuous_norm).inter hc.isClosed.isOpen_compl

def strictTent (V : Set Torus2) : Set (Fin 2 → ℂ) :=
  {w | ∃ (a b : Circle1) (s t : ℝ), s ∈ Ioo (0:ℝ) 1 ∧ t ∈ Ioo (0:ℝ) 1 ∧
    (Metric.ball a (s/2) ×ˢ Metric.ball b (t/2)) ⊆ V ∧
    w 0 ∈ strictArcWindow a s ∧ w 1 ∈ strictArcWindow b t}

theorem strictTent_open (V : Set Torus2) : IsOpen (strictTent V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨a,b,s,t,hs,ht,h,hx,hy⟩
  have hx' := (show Continuous (fun w : Fin 2 → ℂ => w 0) from continuous_apply _).continuousAt
    (x := w) ((strictArcWindow_open a hs.2).mem_nhds hx)
  have hy' := (show Continuous (fun w : Fin 2 → ℂ => w 1) from continuous_apply _).continuousAt
    (x := w) ((strictArcWindow_open b ht.2).mem_nhds hy)
  exact Filter.mem_of_superset (Filter.inter_mem hx' hy') fun z hz =>
    ⟨a,b,s,t,hs,ht,h,hz.1,hz.2⟩

end
end PolydiscLean

