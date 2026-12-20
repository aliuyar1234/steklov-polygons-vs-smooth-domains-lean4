module

public import Steklov.Dirichlet
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small mollifications solve the classical Laplace equation. On an interior
ball a fixed radial average reproduces each of them. Commuting the two
convolutions identifies their pointwise limit with a harmonic function. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane.WeaklyHarmonic

open Set Filter MeasureTheory ContinuousLinearMap Metric Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff Convolution Topology Laplacian

variable {Ω : Set ℂ} {u : H1 Ω} {κ f : ℂ → ℝ} {a : ℂ} {R : ℝ}

private abbrev mult : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
private abbrev act : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ

private lemma smooth (ho : IsOpen Ω) (hg : HasWeakGradient u.val.1 u.val.2)
    (h : WeaklyHarmonic u) (hu : Integrable (Ω.indicator ⇑u.val.1))
    (hx : Integrable (Ω.indicator ⇑u.val.2)) (hk : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hs : ∀ᶠ z in 𝓝 a, ∀ y, z-y ∈ tsupport κ → y ∈ Ω) :
    HarmonicAt (κ ⋆[mult] Ω.indicator ⇑u.val.1) a := by
  refine ⟨(hc.contDiff_convolution_left mult hk hu.locallyIntegrable).contDiffAt.of_le (by simp),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hs] with z hz
  let X := Ω.indicator ⇑u.val.2
  let D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have he : fderiv ℝ (κ ⋆[mult] Ω.indicator ⇑u.val.1) =ᶠ[𝓝 z] D ∘ (κ ⋆[act] X) := by
    filter_upwards [hz] with w hw
    exact ContinuousLinearMap.ext fun v => (inner_gradient_left (x := w) (y := v)).symm.trans
      (congrArg (fun x => ⟪x,v⟫) (Localize.gradient_convolution ho hg hu hx hk hc hw))
  let V y := act.precompL ℂ (fderiv ℝ κ (z-y)) (X y)
  have hi : Integrable V := ((hc.fderiv ℝ).convolutionExists_left _
    (hk.continuous_fderiv (by simp)) hx.locallyIntegrable z).integrable_swap
  have hv (v) : Integrable fun y => V y v := (apply ℝ ℂ v).integrable_comp hi
  have hd := D.hasFDerivAt.comp z (hc.hasFDerivAt_convolution_left act
    (hk.of_le (by simp)) hx.locallyIntegrable z)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.zero_apply,
    he.fderiv_eq,X,hd.fderiv,comp_apply]
  rw [convolution_eq_swap,integral_apply hi,integral_apply hi]
  change ⟪∫ y, V y 1,(1:ℂ)⟫ + ⟪∫ y, V y Complex.I,Complex.I⟫ = 0
  rw [real_inner_comm,real_inner_comm Complex.I,← integral_inner (hv _),← integral_inner (hv _),
    ← integral_add ((hv _).const_inner _) ((hv _).const_inner _)]
  let ψ := -(fun y => κ (z-y))
  have hs' : tsupport ψ ⊆ Ω := by
    unfold ψ; rw [tsupport_neg]
    exact fun y hy => hz.self_of_nhds y
      (tsupport_comp_subset_preimage κ (f := fun w => z-w) (by fun_prop) hy)
  have hh := h ψ (by apply ContDiff.neg; fun_prop) (hc.comp_homeomorph (Homeomorph.subLeft z)).neg hs'
  rw [← integral_indicator ho.measurableSet] at hh
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans hh
  by_cases hy : y ∈ Ω
  · have hψ : gradient ψ y = gradient κ (z-y) := by
      have hd := (hk.differentiable (by simp) (z-y)).hasGradientAt.hasFDerivAt
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hd.comp y ((hasFDerivAt_id y).const_sub z)).neg.congr_fderiv ?_
      ext; simp
    simp only [V,X,indicator_of_mem hy,precompL_apply,lsmul_apply,real_inner_smul_right,
      hψ,← inner_gradient_left,Complex.inner]
    simp
  · simp [V,X,hy]

private lemma radial_mean (hk : Continuous κ) (hs : tsupport κ ⊆ closedBall 0 R)
    (hr : ∀ z w : ℂ, ‖z‖ = ‖w‖ → κ z = κ w) (hf : Continuous f)
    (hh : HarmonicOnNhd f (closedBall a R)) :
    (κ ⋆[mult] f) a = (∫ z, κ z) * f a := by
  have hc : HasCompactSupport κ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport κ) hs
  have hi : Integrable fun z => κ z * f (a-z) :=
    hc.convolutionExists_left mult hk hf.locallyIntegrable a
  change (∫ z, κ z * f (a-z)) = _
  rw [← integral_mul_const,← sub_eq_zero,← integral_sub hi
    ((hk.integrable_of_hasCompactSupport hc).mul_const _),← Complex.integral_comp_polarCoord_symm]
  let P (p : ℝ × ℝ) := Complex.polarCoord.symm p
  let G (p : ℝ × ℝ) := p.1 * (κ (P p) * f (a-P p) - κ (P p) * f a)
  have hp : Continuous P := by unfold P; simp_rw [Complex.polarCoord_symm_apply]; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have ht : IntegrableOn G (Ioc 0 R ×ˢ Ioo (-π) π) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π, G p ∂volume.prod volume) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self (Subset.refl _))
    (s := Ioc 0 R ×ˢ Ioo (-π) π) ?_,setIntegral_prod G ht]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro r h
    have hh' : circleAverage f a (-r) = f a :=
      (hh.mono (closedBall_subset_closedBall (by rw [abs_neg,abs_of_pos h.1]; exact h.2))).circleAverage_eq
    rw [circleAverage_eq_integral_add (-π),intervalIntegral.integral_comp_add_right
      (fun θ => f (circleMap a (-r) θ)),zero_add,show 2*π+ -π = π by ring,
      intervalIntegral.integral_of_le (neg_le_self pi_pos.le),smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ two_pi_pos.ne'] at hh'
    have hc' : (∫ θ in Ioo (-π) π, f (a-P (r,θ))) = ∫ _ in Ioo (-π) π, f a := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_const,volume_real_Ioo,sub_neg_eq_add,
        ← two_mul,max_eq_left two_pi_pos.le,smul_eq_mul,← hh']
      exact integral_congr_ae (.of_forall fun θ => by
        simp [P,circleMap,Complex.exp_ofReal_mul_I,sub_eq_add_neg])
    have he (θ) : κ (P (r,θ)) = κ (r:ℂ) := hr _ _
      (by unfold P; rw [Complex.norm_polarCoord_symm,Complex.norm_real,Real.norm_eq_abs])
    simp only [G,he,← mul_sub,integral_const_mul]
    have hi' : Continuous (fun θ => f (a-P (r,θ))) := by fun_prop
    rw [integral_sub (hi'.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      hc',sub_self,mul_zero,mul_zero]
  · rintro p ⟨hp,hn⟩
    have hz : κ (P p) = 0 := image_eq_zero_of_notMem_tsupport fun h => hn
      ⟨⟨hp.1,by simpa only [P,mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,
        abs_of_pos hp.1] using hs h⟩,hp.2⟩
    simp [G,hz]

private lemma assoc {g : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) (hi : Integrable κ) (a : ℂ) :
    ((f ⋆[mult] g) ⋆[mult] κ) a = (f ⋆[mult] (g ⋆[mult] κ)) a := by
  exact convolution_assoc mult mult mult mult mul_assoc hf.aestronglyMeasurable
    hg.aestronglyMeasurable hi.aestronglyMeasurable
    (.of_forall (hc.convolutionExists_left _ hf hg.locallyIntegrable))
    (.of_forall (hd.norm.convolutionExists_left _ hg.norm hi.norm.locallyIntegrable))
    (hc.norm.convolutionExists_left _ hf.norm
      (hd.norm.continuous_convolution_left _ hg.norm hi.norm.locallyIntegrable).locallyIntegrable a)

private lemma radial (hR : 0 < R) : ∃ κ : ℂ → ℝ, ContDiff ℝ ∞ κ ∧
    tsupport κ ⊆ closedBall 0 R ∧ (∀ z w, ‖z‖ = ‖w‖ → κ z = κ w) ∧ 0 < ∫ z, κ z := by
  let b : ContDiffBump (0 : ℝ) := ⟨R^2/2,R^2,by positivity,half_lt_self (by positivity)⟩
  let g (z : ℂ) := ‖z‖^2
  have hg : ContDiff ℝ ∞ g := contDiff_norm_sq ℝ
  have hk : ContDiff ℝ ∞ (b ∘ g) := b.contDiff.comp hg
  have hs : tsupport (b ∘ g) ⊆ closedBall 0 R := by
    intro z hz
    have hm : g z ∈ tsupport b := tsupport_comp_subset_preimage _ hg.continuous hz
    rw [b.tsupport_eq,mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hm
    rw [mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq hm hR.le
  have hc : HasCompactSupport (b ∘ g) := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs
  refine ⟨_,hk,hs,fun z w h => by simp only [Function.comp_apply,g,h],?_⟩
  refine integral_pos_of_integrable_nonneg_ne_zero hk.continuous
    (hk.continuous.integrable_of_hasCompactSupport hc) (fun _ => b.nonneg) (x := 0) ?_
  simpa only [Function.comp_apply,g,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne'

/-- Weyl's lemma for the distributional gradient graph. -/
theorem representative (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasWeakGradient u.val.1 u.val.2) (h : WeaklyHarmonic u) :
    ∃ f : ℂ → ℝ, ⇑u.val.1 =ᵐ[area Ω] f ∧ HarmonicOnNhd f Ω := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let g := Ω.indicator ⇑u.val.1
  have hu : Integrable g := IntegrableOn.integrable_indicator
    ((Lp.memLp u.val.1).integrable (by norm_num)) ho.measurableSet
  have hx : Integrable (Ω.indicator ⇑u.val.2) := IntegrableOn.integrable_indicator
    ((Lp.memLp u.val.2).integrable (by norm_num)) ho.measurableSet
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨1/(n+1:ℝ)/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F n := (φ n).normed volume ⋆[mult] g
  refine ⟨fun a => limUnder atTop (fun n => F n a),?_,fun a ha => ?_⟩
  · have hv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht
      (K := 2) (.of_forall fun n => by dsimp [φ]; linarith) hu.locallyIntegrable
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hv] with z hz he
    exact (he.limUnder_eq.trans (indicator_of_mem hz _)).symm
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho a ha
  let R := r/4
  have hR : 0 < R := by unfold R; positivity
  have hi {b : ℂ} (hb : dist b a ≤ 2*R) :
      ∀ᶠ z in 𝓝 b, ∀ y : ℂ, z-y ∈ closedBall 0 R → y ∈ Ω := by
    filter_upwards [ball_mem_nhds b hR] with z hz y hy
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm_sub'] at hy
    apply hs
    rw [mem_ball] at hz ⊢
    unfold R at *
    linarith [dist_triangle y z a,dist_triangle z b a]
  obtain ⟨κ,hk,hd,he,hm⟩ := radial hR
  have hc : HasCompactSupport κ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hd
  have hh := smooth ho hg h hu hx hk hc
    ((hi (b := a) (by rw [dist_self]; positivity)).mono fun _ hw y hy => hw y (hd hy))
  refine (harmonicAt_congr_nhds ?_).mpr (hh.const_smul (c := (∫ z, κ z)⁻¹))
  filter_upwards [ball_mem_nhds a hR] with z hz
  have hl := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) ht
    (hc.continuous_convolution_left mult hk.continuous hu.locallyIntegrable) z
  refine ((hl.const_mul (∫ y, κ y)⁻¹).congr' ?_).limUnder_eq
  filter_upwards [ht.eventually (gt_mem_nhds hR)] with n hn
  have hp := (φ n).continuous_normed (μ := volume)
  have hcp := (φ n).hasCompactSupport_normed (μ := volume)
  have hF : HarmonicOnNhd (F n) (closedBall z R) := by
    intro b hb
    have hh : dist b a ≤ 2*R := by
      rw [mem_closedBall] at hb; rw [mem_ball] at hz
      linarith [dist_triangle b z a]
    refine smooth ho hg h hu hx (φ n).contDiff_normed hcp ((hi hh).mono fun w hw y hy => hw y ?_)
    rw [ContDiffBump.tsupport_normed_eq] at hy
    exact closedBall_subset_closedBall hn.le hy
  have hcF : Continuous (F n) := hcp.continuous_convolution_left mult hp hu.locallyIntegrable
  change (∫ y, κ y)⁻¹ * ((φ n).normed volume ⋆[mult] (κ ⋆[mult] g)) z = F n z
  rw [← assoc hp hcp hk.continuous hc hu,
    convolution_symm (f' := κ) mult (by ext; exact mul_comm _ _),
    assoc hk.continuous hc hp hcp hu,radial_mean hk.continuous hd he hcF hF,
    inv_mul_cancel_left₀ hm.ne']

end Steklov.Plane.WeaklyHarmonic
