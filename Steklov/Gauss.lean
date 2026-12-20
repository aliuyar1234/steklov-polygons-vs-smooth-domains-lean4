module

public import Steklov.Flux

/-! Divergence theorem for the geometric charts. The proof discards the
corner parameters only when taking the final tangent limit. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.Tube

open Set Filter MeasureTheory Real Collar Pole
open scoped RealInnerProductSpace Topology NNReal

variable {Ω : Set ℂ} {h : ℝ} {F : ℝ → ℝ → Frame} {l : Loop Ω}
    (c : Tube l h F) {f : ℂ → ℝ}

lemma inside_limit (ho : IsOpen Ω) (hf : IntegrableOn f Ω) :
    Tendsto (fun ε => (∫ z in Ω, f z * c.cut ε z) / ε) (𝓝[>] 0) (𝓝 (∫ z in Ω, f z)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf.norm ?_
  · filter_upwards with ε
    simp_rw [div_eq_mul_inv]
    exact (hf.aestronglyMeasurable.mul
      (c.radius.min_const ε).continuous.aestronglyMeasurable).mul aestronglyMeasurable_const
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards with z
    rw [norm_div,norm_mul,norm_of_nonneg hε.le,
      norm_of_nonneg (show 0 ≤ c.cut ε z from le_min (c.depth z).1 hε.le),div_le_iff₀ hε]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ((c.inside z).mp hz)] with ε he
    dsimp only [cut]; rw [min_eq_right he.2.le,mul_div_cancel_right₀ _ he.1.ne']

private lemma flux_measurable (hf : Continuous f) (v : ℂ) :
    StronglyMeasurable (Function.uncurry (c.flux f v)) := by
  let E := Complex.equivRealProdCLM.symm
  have hd := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
    (measurable_fderiv ℝ c.φ)
  have hu : Continuous (fun w => ⟪Complex.I*v,w⟫) := continuous_const.inner continuous_id
  exact ((hu.measurable.comp hd).mul (hf.comp c.lip.continuous).measurable).stronglyMeasurable.comp_measurable
    E.continuous.measurable

private lemma line_limit (hf : Continuous f) (v : ℂ) :
    Tendsto (fun t => ∫ s in circle, c.flux f v s t) (𝓝[>] 0)
      (𝓝 (∫ s in circle, ⟪Complex.I*v,deriv l.γ s⟫ * f (l.γ s))) := by
  have hm : Continuous (fun z : ℝ × ℝ => f (c.φ ⟨z.1,z.2⟩)) :=
    (hf.comp c.lip.continuous).comp Complex.equivRealProdCLM.symm.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := period ×ˢ Icc 0 h) hm.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖Complex.I*v‖ * (c.K*‖(1:ℂ)‖) * M)
    (Eventually.of_forall fun t => ((c.flux_measurable hf v).comp_measurable
      (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT c.pos] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold flux
    rw [norm_mul]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((fderiv ℝ c.φ _).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ c.lip) 1) (norm_nonneg _)))
      (hM (s,t) ⟨Ioo_subset_Icc_self hs,Ioo_subset_Icc_self ht⟩) (norm_nonneg _) (by positivity)
  · filter_upwards [c.smooth_base,ae_restrict_mem measurableSet_Ioo] with s hd hs
    have he : l.γ =ᶠ[𝓝 s] c.φ ∘ Complex.ofRealCLM := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with w hw; exact (c.base w (Ioo_subset_Icc_self hw)).symm
    have heq : deriv l.γ s = fderiv ℝ c.φ ⟨s,0⟩ 1 := by
      have hd' : DifferentiableAt ℝ c.φ (Complex.ofRealCLM s) := hd.differentiableAt one_ne_zero
      rw [he.deriv_eq,(hd'.hasFDerivAt.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt).deriv]
      rfl
    have hc : ContinuousAt (fun z => ⟪Complex.I*v,fderiv ℝ c.φ z 1⟫ * f (c.φ z)) ⟨s,0⟩ :=
      (continuousAt_const.inner ((hd.continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const)).mul (hf.comp c.lip.continuous).continuousAt
    rw [heq,← c.base s (Ioo_subset_Icc_self hs)]
    exact (hc.tendsto.comp ((Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto (0:ℝ))).mono_left nhdsWithin_le_nhds

private lemma outside_limit (hf : Continuous f) (v : ℂ) :
    Tendsto (fun ε => (∫ t in Ioo 0 ε, ∫ s in circle, c.flux f v s t) / ε) (𝓝[>] 0)
      (𝓝 (∫ s in period, ⟪Complex.I*v,deriv l.γ s⟫ * f (l.γ s))) := by
  have hm : StronglyMeasurable (fun t => ∫ s in circle, c.flux f v s t) :=
    (c.flux_measurable hf v).integral_prod_left
  have hd := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (s := Ici 0)
    (t := Ioi 0) IntervalIntegrable.refl hm.stronglyMeasurableAtFilter
    ((c.line_limit hf v).mono_left inf_le_left)
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at hd
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  rw [slope_def_field,intervalIntegral.integral_same,sub_zero,sub_zero,
    intervalIntegral.integral_of_le he.le,setIntegral_congr_set Ioo_ae_eq_Ioc]

include c in
theorem gauss (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ∀ z ∈ closure Ω, ContDiffAt ℝ 1 f z) (v : ℂ) :
    (∫ z in Ω, fderiv ℝ f z v) = ∫ s in period, ⟪Complex.I*v,deriv l.γ s⟫ * f (l.γ s) := by
  obtain ⟨K,hL⟩ := lip_closure hb hf
  obtain ⟨g,hg,he⟩ := hL.extend_real
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : IntegrableOn (fun z => fderiv ℝ g z v) Ω :=
    (integrable_const (K * ‖v‖)).mono' (measurable_D g v).aestronglyMeasurable
      (.of_forall fun z => (fderiv ℝ g z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hg) v)
  have ht := c.inside_limit ho hi
  have hh : (∫ z in Ω, fderiv ℝ g z v) = ∫ s in period, ⟪Complex.I*v,deriv l.γ s⟫ * g (l.γ s) := by
    refine tendsto_nhds_unique (ht.congr' ?_) (c.outside_limit hg.continuous v)
    filter_upwards [Ioo_mem_nhdsGT c.pos] with ε hε; rw [c.transfer ho hb hg v hε]
  refine Eq.trans (setIntegral_congr_fun ho.measurableSet ?_) (hh.trans
    (setIntegral_congr_fun measurableSet_Icc ?_))
  · intro z hz
    have hw : f =ᶠ[𝓝 z] g := (ho.eventually_mem hz).mono fun _ hw => he (subset_closure hw)
    simp only [hw.fderiv_eq]
  · intro s hs; simp only [he (frontier_subset_closure (l.on_edge hs))]

end Steklov.Plane.Tube
