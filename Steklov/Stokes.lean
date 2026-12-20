module

public import Steklov.Gauss
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! Stokes for two smooth tests and passage to arbitrary weak pairs
in the undifferentiated boundary slot. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open Filter MeasureTheory Set Real Collar Pole
open scoped RealInnerProductSpace ContDiff Topology ENNReal

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {f g : ℂ → ℝ}

namespace Loop

variable (l : Loop Ω)

lemma integral (b c : Data Ω) :
    ⟪b,c⟫ = l.d^2 * ∫ s in period, b (l.γ s) * c (l.γ s) := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  have h (f : ℂ → ℝ) (hf : StronglyMeasurable f) :
      (∫ z, f z ∂edge Ω) = l.d^2 * ∫ s in period, f (l.γ s) := by
    rw [l.length,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
      integral_map_of_stronglyMeasurable l.lip.continuous.measurable hf]
  exact h _ ((Lp.stronglyMeasurable b).mul (Lp.stronglyMeasurable c))

lemma lift {a : ℝ → ℝ} (ha : Measurable a) (hi : MemLp a 2 (volume.restrict period)) :
    ∃ b : Data Ω, ∀ᵐ s ∂volume.restrict period, b (l.γ s) = a s := by
  let : StandardBorelSpace (Ico (-π) π) := measurableSet_Ico.standardBorel
  have hl : MeasurableEmbedding (fun s : Ico (-π) π => l.γ s) :=
    (l.lip.continuous.measurable.comp measurable_subtypeVal).measurableEmbedding
      fun x y h => Subtype.ext (l.simple x.property y.property h)
  obtain ⟨g,hg,he⟩ := hl.exists_measurable_extend (ha.comp measurable_subtypeVal) (fun _ => inferInstance)
  have h : (g ∘ l.γ) =ᵐ[volume.restrict period] a := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ico fun s hs => congrFun he ⟨s,hs⟩
  have hm : MemLp g 2 (edge Ω) := by
    rw [l.length]
    exact ((memLp_map_measure_iff hg.aestronglyMeasurable
      l.lip.continuous.aemeasurable).mpr (hi.ae_eq h.symm)).smul_measure ENNReal.ofReal_ne_top
  exact ⟨_,(l.pull (P := fun z => hm.toLp g z = g z) hm.coeFn_toLp).and h |>.mono
    fun _ hs => hs.1.trans hs.2⟩

lemma along (hb : Bornology.IsBounded Ω) (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) :
    AbsolutelyContinuousOnInterval (f ∘ l.γ) (-π) π ∧
    MemLp (deriv (f ∘ l.γ)) 2 (volume.restrict period) := by
  obtain ⟨K,hL⟩ := lip_closure hb (fun _ hz => (hf _ hz).of_le (by simp))
  have hc := hL.comp l.lip.lipschitzOnWith (s := period)
    (fun _ hs => frontier_subset_closure (l.on_edge hs))
  constructor
  · apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le (neg_le_self pi_pos.le)]
    exact hc
  · obtain ⟨g,hg,he⟩ := hc.extend_real
    refine MemLp.of_bound (measurable_deriv _).aestronglyMeasurable (K*l.d^2) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hh : f ∘ l.γ =ᶠ[𝓝 s] g := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with _ ht; exact he (Ioo_subset_Icc_self ht)
    rw [hh.deriv_eq]; exact norm_deriv_le_of_lipschitz hg

end Loop

namespace Tube

variable {l : Loop Ω} (c : Tube l h F)

private def P (f g : ℂ → ℝ) (v : ℂ) (z : ℂ) := fderiv ℝ f z v * g z

private lemma divergence {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ⟪-Complex.I * gradient f z,gradient g z⟫ =
    fderiv ℝ (P f g Complex.I) z 1 - fderiv ℝ (P f g 1) z Complex.I := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd (v : ℂ) : fderiv ℝ (P f g v) z = fderiv ℝ f z v • fderiv ℝ g z +
      g z • (fderiv ℝ (fderiv ℝ f) z).flip v := by
    unfold P
    have hc : DifferentiableAt ℝ (fun _ : ℂ => v) z := differentiableAt_const _
    rw [fderiv_fun_mul (hdf.clm_apply hc) (hg.differentiableAt (by simp)),fderiv_clm_apply hdf hc]
    simp
  have hs := hf.isSymmSndFDerivAt (by simp) 1 Complex.I
  rw [hd,hd]
  simp [hs,-inner_gradient_right]
  simp only [← inner_gradient_left,Complex.inner]
  simp; ring

include c in
theorem stokes_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) (hg : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ g z) :
    (∫ z in Ω, ⟪-Complex.I * gradient f z,gradient g z⟫) =
    ∫ s in period, deriv (f ∘ l.γ) s * g (l.γ s) := by
  have hc (v : ℂ) (z) (hz : z ∈ closure Ω) : ContDiffAt ℝ 1 (P f g v) z :=
    (((hf z hz).fderiv_right (by simp)).clm_apply contDiffAt_const).mul
      ((hg z hz).of_le (by simp))
  have ha (u v : ℂ) : IntegrableOn (fun z => fderiv ℝ (P f g u) z v) Ω := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact hb.isCompact_closure ?_)
      subset_closure
    exact fun z hz => (((hc u z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have he (u v : ℂ) : IntegrableOn (fun s => ⟪Complex.I*v,deriv l.γ s⟫ * P f g u (l.γ s)) period := by
    have hm : Continuous (fun w => ⟪Complex.I*v,w⟫) := continuous_const.inner continuous_id
    have hi : IntegrableOn (P f g u ∘ l.γ) period := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (show ContinuousOn (P f g u) (closure Ω) from fun z hz =>
        (hc u z hz).continuousAt.continuousWithinAt).comp l.lip.continuous.continuousOn
          fun _ hs => frontier_subset_closure (l.on_edge hs)
    refine hi.bdd_mul (hm.measurable.comp (measurable_deriv l.γ)).aestronglyMeasurable
      (c := ‖Complex.I*v‖ * l.d^2) ?_
    filter_upwards [l.speed] with s hs
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hs.2])
  have H := congrArg₂ (· - ·) (c.gauss ho hb (hc Complex.I) 1) (c.gauss ho hb (hc 1) Complex.I)
  rw [← integral_sub (ha _ _) (ha _ _),← integral_sub (he _ _) (he _ _)] at H
  refine Eq.trans (setIntegral_congr_fun ho.measurableSet (fun z hz =>
    divergence (hf z (subset_closure hz)) (hg z (subset_closure hz)))) (H.trans (integral_congr_ae ?_))
  filter_upwards [l.speed,ae_restrict_mem measurableSet_Icc] with s hd hs
  have ha := (hf _ (frontier_subset_closure (l.on_edge hs))).differentiableAt (by simp)
  rw [(ha.hasFDerivAt.comp_hasDerivAt s hd.1).deriv]
  simp only [P,← inner_gradient_left,Complex.inner]
  simp; ring

include c in
theorem stokes_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ ∞ f z) {x : Field Ω}
    (hx : ⇑x =ᵐ[area Ω] gradient f) {y : Field Ω} {b : Data Ω} (hy : (y,b) ∈ pairs Ω) :
    ⟪turn Ω x,y⟫ = ∫ s in period, deriv (f ∘ l.γ) s * b (l.γ s) := by
  obtain ⟨a,ha⟩ := l.lift (measurable_deriv _) (l.along hb hf).2
  have he (w : Data Ω) : (l.d^2)⁻¹ * ⟪a,w⟫ = ∫ s in period, deriv (f ∘ l.γ) s * w (l.γ s) := by
    rw [l.integral,inv_mul_cancel_left₀ (pow_ne_zero _ l.pos.ne')]
    exact integral_congr_ae (ha.mono fun _ hs => by simp only [hs])
  rw [← he]
  refine Dial.test_closure _ _ _ ?_ (y,b) hy
  rintro ⟨z,u⟩ ⟨g,hg,hz,hu⟩
  rw [he,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ((c.stokes_smooth ho hb hf hg).trans (integral_congr_ae ?_))
  · filter_upwards [Lp.coeFn_smul (-Complex.I) x,hx,hz] with z he hx hz
    change ⟪((-Complex.I) • x : Field Ω) z,_⟫ = _
    simp only [he,Pi.smul_apply,smul_eq_mul,hx,hz]
  · exact (l.pull (P := fun z => u z = g z) hu).mono fun _ h => by simp only [h]

include c in
theorem stokes (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) : Stokes Ω := by
  rintro ⟨x,b⟩ ⟨f,hf,hx,_⟩
  obtain ⟨a,ha⟩ := l.lift (measurable_deriv _) (l.along hb hf).2
  refine ⟨(l.d^2)⁻¹ • a,?_⟩
  rintro ⟨z,u⟩ hu
  rw [c.stokes_pair ho hb hf hx (in_pairs hu),real_inner_smul_left,l.integral,
    inv_mul_cancel_left₀ (pow_ne_zero _ l.pos.ne')]
  exact integral_congr_ae (ha.mono fun _ hs => by simp only [hs])

end Tube
end Steklov.Plane
