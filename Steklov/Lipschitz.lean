module

public import Steklov.Mollify
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith

/-! Lipschitz functions are admissible in the closed Euclidean problem,
with their actual derivatives almost everywhere and pointwise traces. -/

@[expose] public section

noncomputable section

namespace Steklov.Plane

open MeasureTheory Set Filter ContinuousLinearMap Real
open scoped RealInnerProductSpace ContDiff Convolution Topology ENNReal NNReal

variable {Ω : Set ℂ} {C : ℝ≥0} {f : ℂ → ℝ}

lemma measurable_gradient (f : ℂ → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

lemma norm_gradient (h : LipschitzWith C f) (z : ℂ) : ‖gradient f z‖ ≤ C := by
  rw [gradient,LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ h

namespace Mollify

private abbrev prod : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ

private lemma commute (h : LipschitzWith C f) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (a : ℂ) :
    gradient (g ⋆[prod] f) a = (g ⋆[lsmul ℝ ℝ] gradient f) a := by
  have hl := h.continuous.locallyIntegrable (μ := volume)
  have hm := (memLp_top_of_bound (μ := volume) (measurable_gradient f).aestronglyMeasurable _
    (Eventually.of_forall (norm_gradient h))).locallyIntegrable le_top
  let V z := prod.precompL ℂ (fderiv ℝ g (a-z)) (f z)
  have hi : Integrable V := ((hc.fderiv ℝ).convolutionExists_left _
    (hg.continuous_fderiv (by simp)) hl a).integrable_swap
  have hu : Integrable (fun z => g (a-z) • gradient f z) :=
    (hc.convolutionExists_left (lsmul ℝ ℝ) hg.continuous hm a).integrable_swap
  let b z := g (a-z)
  have hb : HasCompactSupport b := hc.comp_homeomorph (Homeomorph.subLeft a)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hb
    (show ContDiff ℝ ∞ b by unfold b; fun_prop) (by simp)
  apply ext_inner_left ℝ
  intro v
  rw [real_inner_comm,inner_gradient_left,
    (hc.hasFDerivAt_convolution_left prod (hg.of_le (by simp)) hl a).fderiv,
    convolution_eq_swap,integral_apply hi,convolution_eq_swap]
  simp only [lsmul_apply,← integral_inner hu]
  refine Eq.trans ?_ ((h.integral_lineDeriv_mul_eq hK hb v (μ := volume)).symm.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hd := ((hg.differentiable (by simp) (a-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_sub a))
    have hd' : DifferentiableAt ℝ b z := hd.differentiableAt
    have he : fderiv ℝ b z = _ := hd.fderiv
    simp [hd'.lineDeriv_eq_fderiv,he,V,prod]
  · refine integral_congr_ae (h.ae_differentiableAt.mono fun z hz => ?_)
    dsimp only [b]; rw [hz.lineDeriv_eq_fderiv,real_inner_smul_right,real_inner_comm,
      inner_gradient_left,mul_comm]

private lemma limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℂ} [IsFiniteMeasure μ] {F : ℕ → ℂ → E} {g : ℂ → E}
    (x : ℕ → Lp E 2 μ) (y : Lp E 2 μ) (hx : ∀ n, ⇑(x n) =ᵐ[μ] F n) (hy : ⇑y =ᵐ[μ] g)
    {R : ℝ} (hb : ∀ n, ∀ᵐ t ∂μ, ‖F n t - g t‖ ≤ R)
    (ht : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (g t))) : Tendsto x atTop (𝓝 y) := by
  let w (n : ℕ) (t : ℂ) := ‖(x n - y) t‖^2
  have he (n) : ∀ᵐ t ∂μ, w n t = ‖F n t - g t‖^2 := by
    filter_upwards [Lp.coeFn_sub (x n) y,hx n,hy] with t h₁ h₂ h₃
    simp only [w,h₁,Pi.sub_apply,h₂,h₃]
  have hu : Tendsto (fun n => ∫ t, w n t ∂μ) atTop (𝓝 (∫ _t, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R^2) (fun n =>
      (Lp.memLp (x n-y)).norm.integrable_sq.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [he n,hb n] with t ht hs
      rw [ht,Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hs _
    · filter_upwards [ae_all_iff.mpr he,ht] with t hh h
      simp only [hh]
      simpa using ((h.sub (tendsto_const_nhds (x := g t))).norm.pow 2)
  have hw (n) : (∫ t, w n t ∂μ) = ‖x n-y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [w,real_inner_self_eq_norm_sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [hw,integral_zero,sqrt_sq (norm_nonneg _),sqrt_zero] using hu.sqrt

end Mollify

open Mollify in
theorem lip_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) [IsFiniteMeasure (edge Ω)]
    (h : LipschitzWith C f) : ∃ x : Field Ω, ∃ b : Data Ω, (x,b) ∈ pairs Ω ∧
    (x : ℂ → ℂ) =ᵐ[area Ω] gradient f ∧ (b : ℂ → ℝ) =ᵐ[edge Ω] f := by
  let : IsFiniteMeasure (area Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨1/(n+1:ℝ)/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩
  let F n := (φ n).normed volume ⋆[Mollify.prod] f
  let G n := (φ n).normed volume ⋆[lsmul ℝ ℝ] gradient f
  have hc (n) : ContDiff ℝ ∞ (F n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    _ (φ n).contDiff_normed h.continuous.locallyIntegrable
  choose x b hp hx hb' using fun n => smooth_pair ho hb (hc n)
  have he (n) : ⇑(x n) =ᵐ[area Ω] G n := (hx n).trans (Eventually.of_forall
    (commute h (φ n).contDiff_normed (φ n).hasCompactSupport_normed))
  have h₁ := MemLp.of_bound (μ := area Ω) (p := 2) (measurable_gradient f).aestronglyMeasurable _
    (Eventually.of_forall (norm_gradient h))
  have h₂ := memLp_compact hb.isCompact_closure h.continuous.continuousOn
    (μ := edge Ω) (ae_restrict_of_forall_mem isClosed_frontier.measurableSet
      fun _ hz => frontier_subset_closure hz)
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm := (memLp_top_of_bound (μ := volume) (measurable_gradient f).aestronglyMeasurable _
    (Eventually.of_forall (norm_gradient h))).locallyIntegrable le_top
  have hg : Tendsto x atTop (𝓝 (h₁.toLp _)) := by
    refine limit x _ he h₁.coeFn_toLp (R := C+C) (fun n => Eventually.of_forall fun z => ?_)
      (ae_restrict_of_ae (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        ht (K := 2) (Eventually.of_forall fun n => by dsimp [φ]; linarith) hm))
    rw [← dist_eq_norm]
    apply (φ n).dist_normed_convolution_le hm.aestronglyMeasurable
    intro w _; rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (norm_gradient h w) (norm_gradient h z))
  have hf : Tendsto b atTop (𝓝 (h₂.toLp _)) := by
    refine limit b _ hb' h₂.coeFn_toLp (R := C) (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall (ContDiffBump.convolution_tendsto_right_of_continuous ht h.continuous))
    rw [← dist_eq_norm]
    apply (φ n).dist_normed_convolution_le h.continuous.aestronglyMeasurable
    intro w hw
    have hr : (φ n).rOut ≤ 1 := div_le_self zero_le_one (by simp)
    exact (h.dist_le_mul w z).trans (mul_le_of_le_one_right (by positivity) (le_trans hw.le hr))
  exact ⟨_,_,(Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hg.prodMk_nhds hf)
    (Eventually.of_forall hp),h₁.coeFn_toLp,h₂.coeFn_toLp⟩

end Steklov.Plane
